/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 2 章　演習問題の解答

第 2 章「プログラミング言語としての Lean」の演習問題の解答例です．

**演習 2.1**　`n * n` を返す関数を定義します．
`square 5` は計算すると `25` になるので，等式は `rfl` で証明できます．
-/
import LeanBook.basic.chapter02

namespace Chapter02.Answers

def square (n : Nat) : Nat :=
  n * n

/-- info: 25 -/
#guard_msgs in
#eval square 5

example : square 5 = 25 :=
  rfl

/-
**演習 2.2**　空のリストの和は `0`，先頭が `x` で残りが `rest` のリストの和は `x + sum rest` です．
-/

def sum (xs : List Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => x + sum rest

example : sum [1, 2, 3, 4] = 10 :=
  rfl

/-
**演習 2.3**　成分ごとに足します．
-/

structure Vec3 where
  x : Int
  y : Int
  z : Int

instance : Add Vec3 where
  add u v := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

example : (⟨1, 2, 3⟩ + ⟨10, 20, 30⟩ : Vec3) = ⟨11, 22, 33⟩ :=
  rfl

/-
**演習 2.4**　「`n = 2 * k + 1` を満たす自然数 `k` が存在する」と定義します．
$7 = 2 \cdot 3 + 1$ なので，証拠は `3` です．
-/

def IsOdd (n : Nat) : Prop :=
  ∃ k : Nat, n = 2 * k + 1

example : IsOdd 7 :=
  ⟨3, rfl⟩

/-
**演習 2.5**　主張は「自然数 `m` が偶数ならば，任意の自然数 `n` について `m + 2 * n` は偶数である」と読めます．
`m` は暗黙の引数，`hm` は「`m` は偶数である」という仮定，`n` は明示的な引数です．
`2 * n` が偶数であることは `isEven_double n` から，偶数の和が偶数であることは `isEven_add` から得られます．
-/

example {m : Nat} (hm : IsEven m) (n : Nat) : IsEven (m + 2 * n) :=
  isEven_add hm (isEven_double n)

/-
**演習 2.6**　`Or P R` は `Or.inl` で `hP` から作り，`And.intro` で `hQ` と組にします．
-/

example (P Q R : Prop) (hP : P) (hQ : Q) : And (Or P R) Q :=
  And.intro (Or.inl hP) hQ

/-
**演習 2.7**　`rfl` で証明できるのは `n * 0 = 0` です．
自然数の掛け算は，2 番目の引数についての再帰で定義されています．
`n * 0` は定義から `0` に計算されるので，両辺は定義によって等しくなります．
`0 * n` は，`n` が変数のままでは計算が進みません．
こちらは `n` についての帰納法で証明される定理 `Nat.zero_mul` を使います．
-/

example (n : Nat) : n * 0 = 0 :=
  rfl

example (n : Nat) : 0 * n = 0 :=
  Nat.zero_mul n

end Chapter02.Answers
