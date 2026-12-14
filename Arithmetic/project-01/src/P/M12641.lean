import P.M91080
import P.M73263
import P.M95189
import P.M87700
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w955610 (v818239 w816080)
open w901613.w885523 (w231743 w366016 w219229 w277387 w453472)
noncomputable section

structure w704127 (δ n : ℕ) : Type 1 where
  K : Type
  [w397363 : Field K]
  [w086941 : NumberField K]
  f : w201436 K δ
  σ : K →+* w687479
  (D J : ℕ)
  C : w572913 f σ n D (n * (finrank ℚ K * D) ^ n) (3 * J)
  g : GL (Fin 3) w687479
  (U τ : ℝ)
  w641148 : n * D ^ n ≤ δ ^ J
  one : 1 ≤ τ ∧ 1 ≤ U
  flat : Flat f σ g U
  low : ∀ j ≤ 3 * J, w135607 τ (C.X j)
  w757149 : ¬ ∃ g', Flat f σ g' (n * (D : ℝ) ^ n * (τ + U / (δ : ℝ) ^ J))
attribute [instance] w704127.w397363 w704127.w086941
structure v623521 (δ : ℕ) : Type 1 where
  two : 2 ≤ δ
  d : ∀ n, w704127 δ n
  j₀ : ℕ → ℕ
  w247121 : ∀ i, ∀ᶠ n in w769829, i ≤ j₀ n ∧ j₀ n + i ≤ 2 * (d n).J ∧ (d n).C.m (j₀ n + i) ≤ δ * (d n).C.m (j₀ n)

abbrev v081207 : w816080 := ⟨ℕ, hyperfilter ℕ, fun n => n,
  tendsto_natCast_atTop_atTop.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)⟩
abbrev Q : Type := v081207.Q
instance : Algebra w687479 Q := (fun σ : w816080 => (inferInstance : Algebra w687479 σ.Q)) v081207
def w231710 (D : ℕ → ℕ) (w : ℕ → ℝ) (a : Q) : Prop := ∃ c : ℕ, ∀ᶠ n in w769829, v818239 ![1, w460362 a n] ≤ c * (D n : ℝ) ^ c * w n
def v229546 (D : ℕ → ℕ) (w : ℕ → ℝ) : Subfield Q := Subfield.closure {a | w231710 D w a}
abbrev w047994 : Type := Projectivization w687479 (Fin 2 → w687479)
abbrev v921748 : Type := Germ w769829 w047994
def v921748.at (a : v921748) (n : ℕ) : w047994 := w460362 a n
def w629898 (G : w704041 w687479 1) (t : Fin 2 → w687479) : Prop := eval t G = 0 ∧ ∀ i, eval t (pderiv i G) = 0

namespace v623521
variable {δ : ℕ} (S : v623521 δ)
def w499190 (n : ℕ) (j : ℤ) : ℕ := (S.j₀ n + j).toNat
def m (n : ℕ) (j : ℤ) : ℕ := (S.d n).C.m (S.w499190 n j)
def ι (n : ℕ) (j : ℤ) (i : Fin 3) : w704041 w687479 1 := map (S.d n).σ (((S.d n).C.C (S.w499190 n j)).ι i)
def w450000 : Subfield Q := Subfield.closure {a | ∀ᶠ n in w769829, w460362 a n ∈ (S.d n).σ.range}
abbrev v760515 : Type := algebraicClosure S.w450000 Q
instance : IsAlgClosed S.v760515 := (algebraicClosure.isAlgClosure S.w450000 Q).isAlgClosed
def v457408 : Subfield S.v760515 :=
  (v229546 (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J).comap (algebraMap S.v760515 Q)
def v888293 {τ : Type} (n : ℕ) (A : MvPolynomial τ S.v760515) : MvPolynomial τ w687479 := v387518 n (map (algebraMap S.v760515 Q) A)
def w031860 (f : E291425.v838904 S.v760515 2) : Prop := f.d = δ ∧ ∀ᶠ n in w769829, ∀ i, S.v888293 n (f.F i) = map (S.d n).σ ((S.d n).f.F i)
def Y (j : ℤ) : Set (w248617 → S.v760515) := {z | ∀ᶠ n in w769829, ∃ t ∈ (S.d n).C.X (S.w499190 n j),
  v821038 n (fun i => (z i : Q)) = Sum.elim (v749107 (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)}
def p (j : ℤ) (a : v921748) (i : Fin 3) : Q := ((fun n => v749107 (S.ι n j) (a.at n).rep i : ℕ → w687479) : Q)
def φ (j : ℤ) (a : v921748) : v921748 := ((fun n => Projectivization.mk w687479 _
  ((((S.d n).C.φ (S.w499190 n j)).map (S.d n).σ).w928304 (a.at n).rep_nonzero) : ℕ → w047994) : v921748)
def N (j : ℤ) (s : Set v921748) : Prop :=
  ∀ c : ℕ, ∃ T : ℕ → Finset w047994, (∀ᶠ n in w769829, c * (T n).card ≤ S.m n j) ∧ ∀ a ∈ s, ∀ᶠ n in w769829, a.at n ∈ T n
def Z₂ (j : ℤ) (A : w704041 S.v760515 2) : Set v921748 := {a | ∀ᶠ n in w769829, w629898 (bind₁ (S.ι n j) (S.v888293 n A)) (a.at n).rep}
def w560785 : Prop := Tendsto (fun n => S.m n 0) w769829 atTop
end v623521

def w468798 (P : ∀ {δ : ℕ} (S : v623521 δ), E291425.v838904 S.v760515 2 → Prop) : Prop := ∀ δ (S : v623521 δ) f, S.w031860 f → P S f

def w311822 : Prop := ∀ δ, 2 ≤ δ → (∀ n, Nonempty (w704127 δ n)) → ∃ (S : v623521 δ) (f : E291425.v838904 S.v760515 2), S.w031860 f
def w793860 : Prop := w468798 fun S f => w366016 S.v457408 ∧ ¬ w219229 S.v457408 f.d f.F
def w858934 : Prop := w468798 fun S f => ∀ j, w693383 f (S.Y j)
def w205635 : Prop := ∀ δ b, 2 ≤ δ → ∃ c : ℕ, ∀ n (d : w704127 δ n), c ≤ n → ∀ (q : w704041 w687479 2) (H : ℝ) (j r : ℕ) (t : v954643 w687479 1),
  w042895 q → q.totalDegree ≤ b → (∀ y, eval (d.g.1 *ᵥ y) q = 0 → eval (d.g.1 *ᵥ d.f.up d.σ y) q = 0) →
  v818239 (fun α : q.support => q.coeff α) ≤ H → r ≤ b → j + b ≤ 2 * d.J →
  eval (d.g.1 *ᵥ (d.f.up d.σ)^[r] ((d.C.C j).v749107 t)) q = 0 → v818239 t ≤ c * (d.D : ℝ) ^ c * (d.τ + (d.U + H) / (δ : ℝ) ^ d.J)
def w647705 : Prop := w468798 fun S f => w355979 f S.v457408 (S.Y 0)
def w563558 : Prop := w468798 fun S f => (S.w560785 → w007618 (S.Y 0)) ∧ (¬ S.w560785 → ∃ b m ι q φ, w083006 f S.v457408 b m ι q φ fun j => S.Y j)
def w846011 : Prop := ∀ s : Finset Q, ∃ C : ℕ, ∀ (m : ℕ → ℕ) (ι : ℕ → Fin 3 → w704041 w687479 1) (q : ℕ → w704041 w687479 2),
  (∀ n, w682678 (m n) (ι n) (q n)) → Tendsto m w769829 atTop → ∀ A : w704041 Q 2, w042895 A → w231743 (Subfield.closure s) A →
  (∀ B, w042895 B → w231743 (Subfield.closure s) B → IsRelPrime A B → ∀ᶠ n in w769829, ∃ T : Finset w047994, T.card ≤ C * m n ∧
    ∀ a : w047994, eval (v749107 (ι n) a.rep) (v387518 n A) = 0 → eval (v749107 (ι n) a.rep) (v387518 n B) = 0 → a ∈ T) ∧
  (Squarefree A → ∀ᶠ n in w769829, ∃ T : Finset w047994, T.card ≤ C * m n ∧ ∀ a : w047994, w629898 (bind₁ (ι n) (v387518 n A)) a.rep → a ∈ T)
def w012145 : Prop := w468798 fun S f => S.w560785 → ∃ e, w044580 f S.p S.φ e S.N S.Z₂
def w755779 : Prop := w468798 fun S f => S.w560785 → ∃ O, w179820 f {A | ∀ j, S.N j {a | aeval (S.p j a) A = 0}} O

def w933923 : Prop := w616241.w878797 → w858934
def w759500 : Prop := w157879 → w205635
def w095881 : Prop := w811773 → w277387 → w453472 → w205635 → w647705
def w021928 : Prop := w157879 → w858934 → w563558
def w523813 : Prop := w262917 → w157879 → w846011
def w977477 : Prop := w811773 → w157879 → w846011 → w012145
def w615485 : Prop := w157879 → w755779

theorem w256310 (w : w311822) (e : w793860) (fx : w858934) (t : w647705) (b : w563558) (n : w012145) (s : w755779) (h7 : w649498) (g : w802107) (p : w896348)
    (w911673 : w259598) : w813414 := fun δ h2 => by
  by_contra h
  push Not at h
  obtain ⟨S, f, hf⟩ := w δ h2 fun n => by
    obtain ⟨K, _, _, f, σ, D, J, C, g, U, τ, a1, a2, a3, w560602, w531508, w142267⟩ := h n n
    exact ⟨⟨K, f, σ, D, J, C, g, U, τ, a1, ⟨a2, a3⟩, w560602, w531508, fun ⟨g', h⟩ => w142267 g' h⟩⟩
  have d2 : 2 ≤ f.d := h2.trans_eq hf.1.symm
  obtain ⟨c, e⟩ := e δ S f hf
  by_cases u : S.w560785
  · obtain ⟨_, n⟩ := n δ S f hf u
    obtain ⟨_, s⟩ := s δ S f hf u
    exact e (h7 _ _ f d2 _ _ _ _ _ _ _ _ _ n s c ((b δ S f hf).1 u) (t δ S f hf) (fx δ S f hf 0))
  · obtain ⟨_, _, _, _, _, b⟩ := (b δ S f hf).2 u
    obtain ⟨Ω, _, _, _, _, _, _, _, _, g⟩ := g _ f d2 _ _ _ _ _ _ _ c b
    obtain ⟨_, p⟩ := p _ Ω f d2 _ _ _ _ _ _ _ g
    exact e (w911673 _ Ω f d2 _ _ _ _ _ _ _ _ c g p)

end
end w901613.w546555
