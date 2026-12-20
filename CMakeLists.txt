cmake_minimum_required(VERSION 3.16)
project(pftlib VERSION 0.0.1 LANGUAGES CXX)

# Header-only C++20 library, no dependencies. GCC or Clang (unsigned __int128).
option(PFT_NATIVE "Throughput builds only: -march=native (never for correctness rows)" OFF)
option(PFT_SANITIZE "ASan + UBSan build of the tests" OFF)

add_library(pft INTERFACE)
target_include_directories(pft INTERFACE ${CMAKE_CURRENT_SOURCE_DIR}/include)
target_compile_features(pft INTERFACE cxx_std_20)

find_package(Threads REQUIRED)
target_link_libraries(pft INTERFACE Threads::Threads)

set(PFT_FLAGS -Wall -Wextra)
if(PFT_NATIVE)
  list(APPEND PFT_FLAGS -march=native)
endif()
if(PFT_SANITIZE)
  list(APPEND PFT_FLAGS -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
endif()

add_executable(pft_conformance tests/conformance.cpp)
target_include_directories(pft_conformance PRIVATE tests)
target_link_libraries(pft_conformance PRIVATE pft)
target_compile_options(pft_conformance PRIVATE ${PFT_FLAGS})
if(PFT_SANITIZE)
  target_link_options(pft_conformance PRIVATE -fsanitize=address,undefined)
endif()

add_executable(pftbench bench/pftbench.cpp)
target_link_libraries(pftbench PRIVATE pft)
target_compile_options(pftbench PRIVATE ${PFT_FLAGS})

enable_testing()
add_test(NAME conformance COMMAND pft_conformance)
