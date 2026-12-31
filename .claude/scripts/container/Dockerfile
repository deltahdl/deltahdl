FROM ubuntu:latest
ARG LLVM_MAJOR
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
    && apt-get install --yes --no-install-recommends \
       ca-certificates cmake curl ninja-build poppler-utils python3 yamllint \
    && rm -rf /var/lib/apt/lists/*
RUN . /etc/os-release \
    && curl --fail --show-error --location --retry 5 \
       --output /etc/apt/trusted.gpg.d/apt.llvm.org.asc \
       https://apt.llvm.org/llvm-snapshot.gpg.key \
    && suite="llvm-toolchain-${VERSION_CODENAME}-${LLVM_MAJOR}" \
    && echo "deb http://apt.llvm.org/${VERSION_CODENAME}/ ${suite} main" \
       > /etc/apt/sources.list.d/llvm.list \
    && apt-get update \
    && apt-get install --yes --no-install-recommends \
       "clang-${LLVM_MAJOR}" "clang-format-${LLVM_MAJOR}" "lld-${LLVM_MAJOR}" \
       "llvm-${LLVM_MAJOR}" "libclang-rt-${LLVM_MAJOR}-dev" \
    && rm -rf /var/lib/apt/lists/*
RUN ln -s "/usr/lib/llvm-${LLVM_MAJOR}/bin/clang" /usr/bin/cc \
    && ln -s "/usr/lib/llvm-${LLVM_MAJOR}/bin/clang++" /usr/bin/c++
ENV PATH="/usr/lib/llvm-${LLVM_MAJOR}/bin:${PATH}"
