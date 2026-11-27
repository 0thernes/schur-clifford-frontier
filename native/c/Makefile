# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
CC ?= gcc
NASM ?= nasm
CFLAGS_BASE = -O2 -std=c11 -Wall -Wextra -Werror

UNAME_S := $(shell uname -s 2>/dev/null || echo Windows)
ifeq ($(OS),Windows_NT)
  NASM_FMT = win64
  NASM_DEF = -DWIN64
  OBJ_EXT = .obj
  EXE_EXT = .exe
  SAN_FLAGS =
else ifeq ($(UNAME_S),Darwin)
  NASM_FMT = macho64
  NASM_DEF = -DSYSV
  OBJ_EXT = .o
  EXE_EXT =
  SAN_FLAGS = -fsanitize=address,undefined -fno-omit-frame-pointer
else
  NASM_FMT = elf64
  NASM_DEF = -DSYSV
  OBJ_EXT = .o
  EXE_EXT =
  SAN_FLAGS = -fsanitize=address,undefined -fno-omit-frame-pointer
endif

ASM_SRC = ../asm/gf8_schur_kernel.asm
ASM_OBJ = gf8_schur_kernel$(OBJ_EXT)

.PHONY: all portable fuzz fuzz-san tsotchke clean test

all: clifford_ceiling_c11$(EXE_EXT) fuzz_schur$(EXE_EXT) cbmc_harness$(EXE_EXT) tsotchke_quantum_bridge$(EXE_EXT)

tsotchke_quantum_bridge$(EXE_EXT): tsotchke_quantum_bridge.c
	$(CC) $(CFLAGS_BASE) -D_POSIX_C_SOURCE=200809L -c -I../../third_party/qgtl/include -I../../third_party/qgtl/stub -I../../third_party/quantum_rng/src tsotchke_quantum_bridge.c -o tsotchke_quantum_bridge.o
	$(CC) -O2 -std=gnu11 -D_USE_MATH_DEFINES -D_GNU_SOURCE -c -I../../third_party/qgtl/include -I../../third_party/qgtl/stub ../../third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c -o diffgeo.o
	$(CC) -O2 -std=gnu11 -D_USE_MATH_DEFINES -D_GNU_SOURCE -c -I../../third_party/quantum_rng/src ../../third_party/quantum_rng/src/quantum_rng/quantum_rng.c -o qrng.o
	$(CC) -O2 tsotchke_quantum_bridge.o diffgeo.o qrng.o -lm -o $@
	rm -f tsotchke_quantum_bridge.o diffgeo.o qrng.o

$(ASM_OBJ): $(ASM_SRC)
	$(NASM) -f $(NASM_FMT) $(NASM_DEF) $(ASM_SRC) -o $(ASM_OBJ)

clifford_ceiling_c11$(EXE_EXT): clifford_ceiling_c11.c $(ASM_OBJ)
	$(CC) $(CFLAGS_BASE) -DUSE_ASM_KERNEL clifford_ceiling_c11.c $(ASM_OBJ) -o $@

portable: clifford_ceiling_c11.c
	$(CC) $(CFLAGS_BASE) clifford_ceiling_c11.c -o clifford_ceiling_c11_portable$(EXE_EXT)

fuzz_schur$(EXE_EXT): fuzz_schur.c $(ASM_OBJ)
	$(CC) $(CFLAGS_BASE) -DUSE_ASM_KERNEL fuzz_schur.c $(ASM_OBJ) -o $@

cbmc_harness$(EXE_EXT): cbmc_harness.c
	$(CC) $(CFLAGS_BASE) cbmc_harness.c -o $@

fuzz-san: clifford_ceiling_c11.c fuzz_schur.c cbmc_harness.c
	$(CC) -O1 -g -std=c11 -Wall -Wextra -Werror $(SAN_FLAGS) clifford_ceiling_c11.c -o clifford_ceiling_c11_san$(EXE_EXT)
	$(CC) -O1 -g -std=c11 -Wall -Wextra -Werror $(SAN_FLAGS) fuzz_schur.c -o fuzz_schur_san$(EXE_EXT)
	$(CC) -O1 -g -std=c11 -Wall -Wextra -Werror $(SAN_FLAGS) cbmc_harness.c -o cbmc_harness_san$(EXE_EXT)
	./clifford_ceiling_c11_san$(EXE_EXT) --json > /dev/null
	./fuzz_schur_san$(EXE_EXT) 100000
	./cbmc_harness_san$(EXE_EXT)

test: all
	./clifford_ceiling_c11$(EXE_EXT) --json
	./fuzz_schur$(EXE_EXT) 100000
	./cbmc_harness$(EXE_EXT)

clean:
	rm -f $(ASM_OBJ) clifford_ceiling_c11$(EXE_EXT) clifford_ceiling_c11_portable$(EXE_EXT) \
	      clifford_ceiling_c11_san$(EXE_EXT) fuzz_schur$(EXE_EXT) fuzz_schur_san$(EXE_EXT) \
	      cbmc_harness$(EXE_EXT) cbmc_harness_san$(EXE_EXT) tsotchke_quantum_bridge$(EXE_EXT)
