cmake_minimum_required(VERSION 3.28)
project(deltahdl VERSION 0.1.0 LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

set(CMAKE_CXX_SCAN_FOR_MODULES OFF)

option(DELTAHDL_COVERAGE "Enable code coverage instrumentation" OFF)
option(DELTAHDL_SANITIZERS "Enable ASan + UBSan" OFF)
option(DELTAHDL_TSAN "Enable ThreadSanitizer" OFF)

if(DELTAHDL_COVERAGE)
    add_compile_options(-fprofile-instr-generate -fcoverage-mapping)
    add_link_options(-fprofile-instr-generate -fcoverage-mapping -fuse-ld=lld)
endif()

if(DELTAHDL_SANITIZERS)
    add_compile_options(-fsanitize=address,undefined -fno-omit-frame-pointer)
    add_link_options(-fsanitize=address,undefined)
endif()

if(DELTAHDL_TSAN)
    add_compile_options(-fsanitize=thread -fno-omit-frame-pointer)
    add_link_options(-fsanitize=thread)
endif()

add_compile_options(-Wall -Wextra -Wpedantic -Werror)

if(APPLE)
    add_compile_options(-include stdint.h)
endif()

add_subdirectory(src)

include(CTest)
if(BUILD_TESTING)
    add_subdirectory(test)
    add_test(
        NAME supplemental_e2e_tests
        COMMAND ${CMAKE_COMMAND} -E env
            PYTHONPATH=${CMAKE_CURRENT_SOURCE_DIR}:${CMAKE_CURRENT_SOURCE_DIR}/scripts
            python3 -m run_supplemental_e2e_tests
        WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}
    )
    set_tests_properties(supplemental_e2e_tests PROPERTIES LABELS "e2e")
endif()
