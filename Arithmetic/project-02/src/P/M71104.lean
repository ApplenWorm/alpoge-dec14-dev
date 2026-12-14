import P.M21158
import P.M73250
import P.M49711

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

structure v483322 : Prop where
  w537204 : w032377
  loc : w454377
  laurent : v349236.v674092
  gauge : w880667.v100803
  w354144 : w281130.w420249
  w139770 : w281130.w939193
  w809234 : w281130.w349225
  w805439 : w281130.w803877
  w352270 : w281130.w691219
  w369709 : w281130.w150220
  w799417 : w281130.w485099
  drop : w281130.v717220
  rings : v084879.w062003
  one : v084879.w445608
  deg : v084879.w358843
  mul : v084879.w111017
  w906912 : v084879.w370688
  w233169 : v084879.w926472
  val : Val.v602443

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

def v142819 (n : ℕ) : Set F := {q | q ∈ X.R n 0 ∧ w460837 X n b q ≤ 1}

def w374760 : Set F := {φ | ∃ a ∈ v142819 X b 7, ∃ a' ∈ v142819 X b 7, φ = a * X.D a' - a' * X.D a}

def v347419 (A B : Set F) : Set F := {φ | ∃ a ∈ A, ∃ a' ∈ B, φ = a * a'}

variable {S : w753444 L} (M : w289150 Ω F S)

def w360801 (β : S.w931005) (a : F) : Prop := ∃ a₁ ∈ M.v129527 β, ∃ a₂ ∈ M.v129527 β, a = M.par β * a₁ + M.par (S.w224517 β) * a₂

def v951689 (n : ℕ) (β : S.w931005) (q : F) : S.K β.1 := M.red β.1 (q * M.gen X β ^ n)

def w564828 (β : S.w931005) (y : S.K β.1) : Prop := y ≠ 0 ∧ β.2.v121985 y = if β ∈ S.v259673 then 1 else 0

def w960669 (S : w753444 L) (E : Finset S.w931005) : Prop := E ⊆ S.w076362 ∧ ∀ β ∈ S.w076362, β ∈ E ↔ S.w278090 β ∉ E

structure w279396 (T : Set S.ι) (l : ℝ) : Prop where
  w576357 : S.w637681 T
  two : ∀ i ∈ T, S.val i = 2
  w144029 : S.v562112
  alt : ∀ γ ∈ S.v259673, γ.1 ∉ T → (S.d γ.1 = 0 ↔ 0 < S.d (S.next T γ).1)
  one : ∀ γ ∈ S.v259673, ∀ γ' ∈ S.v259673, γ ≠ γ' → γ.1 = γ'.1 → γ.1 ∉ T → S.d γ.1 = 0 →
    ((S.w224517 γ).1 ∈ T ↔ (S.w224517 γ').1 ∉ T)
  len : ∀ γ ∈ S.w076362, if (S.w224517 γ).1 ∈ T then l < M.v725453 γ else M.v725453 γ = l

structure w943029 (E : Finset S.w931005) (μ : Ω) : Prop where
  w093986 : S.w252693
  w755921 : w960669 S E
  small : μ ≠ 0 ∧ b μ < 1
  len : ∀ β ∈ E, M.v725453 (S.w278090 β) = w553964 (b μ) ∧ w553964 (b μ) < M.v725453 β

structure w566199 (E : Finset S.w931005) (k : ℕ) (s t : F) : Prop where
  mem : s ∈ v142819 X b k ∧ t ∈ v142819 X b k ∧ s ≠ 0
  node : ∀ β ∈ S.v259673, w360801 M β (s * M.gen X β ^ k) ∧ w360801 M β (t * M.gen X β ^ k)
  long : ∀ β ∈ E, β.2.v121985 (v951689 X M k β s) = 1 ∧ β.2.v494659 2 (v951689 X M k β t)
  short : ∀ β ∈ S.w076362, β ∉ E → β.2.v121985 (v951689 X M k β s) = 1 ∧ β.2.v121985 (v951689 X M k β t) = 1
  smooth : ∀ β ∉ S.v259673, 0 < S.d β.1 → β.2.val (v951689 X M k β s) ≠ 0 ∨ β.2.val (v951689 X M k β t) ≠ 0

def w869807 (β : S.w931005) (k : ℕ) (s t a : F) : Prop :=
  ∃ u ∈ M.v129527 β, ∃ v ∈ M.v129527 β, a = s * M.gen X β ^ k * u + t * M.gen X β ^ k * v

omit [Algebra L Ω] in
theorem w040462 (P : Finset S.w931005) (η : F) :
    η ∈ w717762 X b M P ↔ η ∈ v142819 X b 2 ∧ ∀ β ∈ P, w360801 M β (η * M.gen X β ^ 2) :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

section w745122

variable {b} {A B : Set F}

theorem w540369 (A : Set F) : v248192 (v115716 b) A = Submodule.span b.integer A := by
  ext φ
  rw [SetLike.mem_coe, Submodule.mem_span_set']
  constructor
  · rintro ⟨n, c, q, h, rfl⟩
    exact ⟨n, fun i => ⟨c i, by exact_mod_cast (h i).2⟩, fun i => ⟨q i, (h i).1⟩, rfl⟩
  · rintro ⟨n, c, q, rfl⟩
    exact ⟨n, fun i => c i, fun i => q i, fun i => ⟨(q i).2, by exact_mod_cast (c i).2⟩, rfl⟩

theorem w173369 {a : F} (h : a ∈ A) : a ∈ v248192 (v115716 b) A := by
  rw [w540369]; exact Submodule.subset_span h

theorem w551830 : (0 : F) ∈ v248192 (v115716 b) A := by
  rw [w540369]; exact Submodule.zero_mem _

theorem w952185 {a a' : F} (h : a ∈ v248192 (v115716 b) A) (h' : a' ∈ v248192 (v115716 b) A) : a + a' ∈ v248192 (v115716 b) A := by
  rw [w540369] at *; exact Submodule.add_mem _ h h'

theorem w872667 {a : F} {c : Ω} (hc : b c ≤ 1) (h : a ∈ v248192 (v115716 b) A) : c • a ∈ v248192 (v115716 b) A := by
  rw [w540369] at *; exact Submodule.smul_mem _ (⟨c, hc⟩ : b.integer) h

theorem w656315 {ι : Type} (s : Finset ι) (a : ι → F) (h : ∀ i ∈ s, a i ∈ v248192 (v115716 b) A) :
    ∑ i ∈ s, a i ∈ v248192 (v115716 b) A := by
  rw [w540369] at *; exact Submodule.sum_mem _ h

theorem w936560 (p : F → Prop) (h0 : p 0) (hA : ∀ a ∈ A, p a) (w081924 : ∀ a a', p a → p a' → p (a + a'))
    (hs : ∀ (c : Ω) a, b c ≤ 1 → p a → p (c • a)) {a : F} (h : a ∈ v248192 (v115716 b) A) : p a := by
  rw [w540369] at h
  induction h using Submodule.span_induction with
  | mem x hx => exact hA x hx
  | zero => exact h0
  | add x y _ _ hx hy => exact w081924 x y hx hy
  | smul c x _ hx => exact hs c x c.2 hx

theorem w015222 (f : F →ₗ[Ω] F) (hf : ∀ a ∈ A, f a ∈ v248192 (v115716 b) B) {a : F} (h : a ∈ v248192 (v115716 b) A) :
    f a ∈ v248192 (v115716 b) B :=
  w936560 (fun a => f a ∈ v248192 (v115716 b) B) (by simpa using w551830) hf
    (fun _ _ h h' => by simpa using w952185 h h') (fun _ _ hc h => by simpa using w872667 hc h) h

theorem w652686 (hAB : A ⊆ v248192 (v115716 b) B) : v248192 (v115716 b) A ⊆ v248192 (v115716 b) B := fun _ h => w015222 .id hAB h

end w745122

end w439130.w893729.Loc
