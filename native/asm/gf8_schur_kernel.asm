; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
;
; Branchless x86-64 NASM kernel for GF(8) = F_2[a]/(a^3 + a + 1) arithmetic
; and 4-variable Boolean derivative truth-table kernels (Pillars III & V).
;
; Supports BOTH Windows x64 ABI (-DWIN64 -f win64) and System V AMD64 ABI (-f elf64).
; Exported C symbols:
;   uint8_t  gf8_mul_asm(uint8_t a, uint8_t b);
;   uint8_t  gf8_sq_asm(uint8_t a);
;   uint8_t  gf8_pow7_asm(uint8_t a);
;   uint16_t anf16_xor_deriv_asm(uint16_t truth_table, uint8_t shift_a);

bits 64
default rel

section .text

global gf8_mul_asm
global gf8_sq_asm
global gf8_pow7_asm
global anf16_xor_deriv_asm

; ---------------------------------------------------------------------------
; uint8_t gf8_mul_asm(uint8_t a, uint8_t b)
; Computes a * b in F_2[x]/(x^3 + x + 1) (irreducible polynomial 0x0B)
; completely branchless across 3 bit-steps.
; ---------------------------------------------------------------------------
gf8_mul_asm:
%ifdef WIN64
    mov eax, ecx        ; a
    mov r8d, edx        ; b
%else
    mov eax, edi        ; a
    mov r8d, esi        ; b
%endif
    and eax, 7          ; a &= 7
    and r8d, 7          ; b &= 7
    xor r9d, r9d        ; acc = 0

    ; Step 0
    mov r10d, r8d
    and r10d, 1
    neg r10d            ; mask = -(b & 1)
    and r10d, eax
    xor r9d, r10d
    shr r8d, 1
    shl eax, 1
    mov r11d, eax
    shr r11d, 3
    and r11d, 1
    neg r11d            ; hi_mask = -((a >> 3) & 1)
    and r11d, 0x0B
    xor eax, r11d

    ; Step 1
    mov r10d, r8d
    and r10d, 1
    neg r10d
    and r10d, eax
    xor r9d, r10d
    shr r8d, 1
    shl eax, 1
    mov r11d, eax
    shr r11d, 3
    and r11d, 1
    neg r11d
    and r11d, 0x0B
    xor eax, r11d

    ; Step 2
    mov r10d, r8d
    and r10d, 1
    neg r10d
    and r10d, eax
    xor r9d, r10d

    mov eax, r9d
    and eax, 7
    ret

; ---------------------------------------------------------------------------
; uint8_t gf8_sq_asm(uint8_t a)
; Frobenius map x -> x^2 in GF(8) via branchless gf8_mul_asm(a, a).
; ---------------------------------------------------------------------------
gf8_sq_asm:
%ifdef WIN64
    mov edx, ecx
%else
    mov esi, edi
%endif
    jmp gf8_mul_asm

; ---------------------------------------------------------------------------
; uint8_t gf8_pow7_asm(uint8_t a)
; Computes a^7 = a * a^2 * a^4 in GF(8) using branchless multiplication.
; ---------------------------------------------------------------------------
gf8_pow7_asm:
    push rbx
    push r12
%ifdef WIN64
    sub rsp, 32         ; Win64 shadow space (aligned 16B: +16 pushes +8 ret +32 = 56? Wait: 2 pushes=16, ret=8 -> rsp%16==8, sub 40!)
    sub rsp, 8
    mov ebx, ecx
    and ebx, 7          ; rbx = a
    mov ecx, ebx
    call gf8_sq_asm
    mov r12d, eax       ; r12 = a^2
    mov ecx, ebx
    mov edx, r12d
    call gf8_mul_asm    ; eax = a^3
    mov ebx, eax        ; rbx = a^3
    mov ecx, r12d
    call gf8_sq_asm     ; eax = a^4
    mov ecx, ebx
    mov edx, eax
    call gf8_mul_asm    ; eax = a^7
    add rsp, 40
%else
    sub rsp, 8          ; SysV 16B alignment (2 pushes + ret = 24 -> +8 = 32)
    mov ebx, edi
    and ebx, 7          ; rbx = a
    mov edi, ebx
    call gf8_sq_asm
    mov r12d, eax       ; r12 = a^2
    mov edi, ebx
    mov esi, r12d
    call gf8_mul_asm    ; eax = a^3
    mov ebx, eax        ; rbx = a^3
    mov edi, r12d
    call gf8_sq_asm     ; eax = a^4
    mov edi, ebx
    mov esi, eax
    call gf8_mul_asm    ; eax = a^7
    add rsp, 8
%endif
    pop r12
    pop rbx
    ret

; ---------------------------------------------------------------------------
; uint16_t anf16_xor_deriv_asm(uint16_t truth_table, uint8_t shift_a)
; Computes the 16-bit derivative truth table D_a f(x) = f(x ^ a) ^ f(x)
; for x in {0..15}.
; ---------------------------------------------------------------------------
anf16_xor_deriv_asm:
%ifdef WIN64
    mov r8d, ecx        ; tt
    mov r9d, edx        ; a
%else
    mov r8d, edi        ; tt
    mov r9d, esi        ; a
%endif
    and r8d, 0xFFFF
    and r9d, 15
    xor eax, eax        ; out = 0
    xor r10d, r10d      ; x = 0
.loop:
    ; bit0 = (tt >> x) & 1
    mov ecx, r10d
    mov r11d, r8d
    shr r11d, cl
    and r11d, 1

    ; bit1 = (tt >> (x ^ a)) & 1
    mov ecx, r10d
    xor ecx, r9d
    mov edx, r8d
    shr edx, cl
    and edx, 1

    xor edx, r11d       ; d = bit0 ^ bit1
    mov ecx, r10d
    shl edx, cl
    or eax, edx

    inc r10d
    cmp r10d, 16
    jl .loop
    ret

%ifndef WIN64
section .note.GNU-stack noalloc noexec nowrite progbits
%endif
