ARG UBUNTU
FROM ubuntu:${UBUNTU} AS base
LABEL deltahdl-lint=image
ARG GXX
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates cmake curl ninja-build python3 ${GXX}
ARG LLVM_MAJOR
RUN curl -fSL --retry 5 --retry-all-errors --connect-timeout 10 \
      -o /etc/apt/trusted.gpg.d/apt.llvm.org.asc https://apt.llvm.org/llvm-snapshot.gpg.key \
 && . /etc/os-release \
 && echo "deb http://apt.llvm.org/${VERSION_CODENAME}/ llvm-toolchain-${VERSION_CODENAME}-${LLVM_MAJOR} main" \
      > /etc/apt/sources.list.d/llvm.list

FROM base AS lint
ARG LLVM_MAJOR
ARG LLVM_VERSION
RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      clang-${LLVM_MAJOR}=${LLVM_VERSION} \
      clang-tidy-${LLVM_MAJOR}=${LLVM_VERSION} \
      clang-tools-${LLVM_MAJOR}=${LLVM_VERSION}
ENV PATH=/usr/lib/llvm-${LLVM_MAJOR}/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin
