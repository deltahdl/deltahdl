include(FetchContent)

set(DELTAHDL_GOOGLETEST_URL_DEFAULT
    "https://github.com/google/googletest/archive/refs/heads/main.tar.gz")

if(DEFINED ENV{DELTAHDL_GOOGLETEST_URL})
    set(DELTAHDL_GOOGLETEST_URL "$ENV{DELTAHDL_GOOGLETEST_URL}")
else()
    set(DELTAHDL_GOOGLETEST_URL "${DELTAHDL_GOOGLETEST_URL_DEFAULT}")
endif()

FetchContent_Declare(
    googletest
    URL "${DELTAHDL_GOOGLETEST_URL}"
    PATCH_COMMAND sed -i.bak
        -e "s/ImplicitCast_<char32_t>(c)/static_cast<char32_t>(c)/"
        googletest/include/gtest/gtest-printers.h
)
if(DELTAHDL_COVERAGE)
    set(BUILD_SHARED_LIBS ON)
endif()
FetchContent_MakeAvailable(googletest)
unset(BUILD_SHARED_LIBS)
if(DELTAHDL_COVERAGE)
    target_compile_options(gtest PRIVATE
        -fno-profile-instr-generate -fno-coverage-mapping)
    target_link_options(gtest PRIVATE
        -fno-profile-instr-generate -fno-coverage-mapping)
endif()

include(GoogleTest)

add_library(test_case_markers OBJECT
    ${CMAKE_SOURCE_DIR}/lib/cpp/test_case_markers/case_markers.cpp)
target_link_libraries(test_case_markers PUBLIC GTest::gtest)

add_library(outside_use_proof_library SHARED EXCLUDE_FROM_ALL
    ${CMAKE_SOURCE_DIR}/lib/cpp/test_case_markers/outside_use_proof_library.cpp)

add_executable(outside_use_proof EXCLUDE_FROM_ALL
    ${CMAKE_SOURCE_DIR}/lib/cpp/test_case_markers/outside_use_proof.cpp)
target_link_libraries(outside_use_proof PRIVATE
    test_case_markers ${CMAKE_DL_LIBS})
target_compile_definitions(outside_use_proof PRIVATE
    DELTAHDL_OUTSIDE_USE_PROOF_LIBRARY="$<TARGET_FILE:outside_use_proof_library>")
add_dependencies(outside_use_proof outside_use_proof_library)

set(tier_test_program_dir ${CMAKE_CURRENT_BINARY_DIR})

function(add_tier_test target source)
    add_executable(${target} ${source})
    target_link_libraries(${target} PRIVATE
        deltahdl_lib test_case_markers)
    target_include_directories(${target} PRIVATE
        ${CMAKE_SOURCE_DIR}/lib/cpp/test_builders
        ${CMAKE_SOURCE_DIR}/lib/cpp/test_fixtures
        ${CMAKE_SOURCE_DIR}/lib/cpp/test_helpers
        ${CMAKE_SOURCE_DIR}/lib/cpp/test_models)
    set_target_properties(${target} PROPERTIES
        RUNTIME_OUTPUT_DIRECTORY ${tier_test_program_dir})
    if(DELTAHDL_COVERAGE)
        set_target_properties(${target} PROPERTIES
            BUILD_RPATH "$ORIGIN/../src;$ORIGIN/../lib")
        target_link_options(${target} PRIVATE -Wl,--strip-all)
    endif()
    gtest_discover_tests(${target}
        WORKING_DIRECTORY ${tier_test_program_dir}
        ${ARGN})
endfunction()

function(add_unit_test name)
    add_tier_test(${name} ${name}.cpp)
endfunction()

function(add_integration_test name)
    add_tier_test(integration_${name} ${name}.cpp
        PROPERTIES RESOURCE_LOCK integration_${name})
endfunction()

add_subdirectory(src/unit)
add_subdirectory(src/integration)
