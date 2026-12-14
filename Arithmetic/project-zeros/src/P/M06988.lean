module
public import P.M48164
public import P.M28366
public import P.M93660
public import P.M70722
public import P.M43040
public import P.M79236

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 v767560 w920300.w047857 w920300.Filter

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

namespace w449496

theorem w194281 {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    4 * o + 2 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w795835 : (8 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (8 : ℝ) ^ 6 ≤ 10 ^ 6).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos w404670 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast w404670.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast w404670.le]; congr 1; norm_num
  have w911673 : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast w404670.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have w189795 : a ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have h1 : (1 / 8 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have w860464 : 1 / T ≤ (1 / 8 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) w795835
    linarith
  rw [h2]
  rw [h3] at ho
  have hsq : 0 ≤ a ^ 2 := by positivity
  have hb : a ^ 3 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have w456038 : a ^ 2 * a ≤ a ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left w189795 hsq
  have w475049 : a ^ 2 * (a * a ^ 3) ≤ a ^ 2 * (1 / 8 * 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul w189795 hb (by positivity) (by norm_num)) hsq
  have w694113 : a ^ 3 = a ^ 2 * a := by ring
  have w727708 : a ^ 6 = a ^ 2 * (a * a ^ 3) := by ring
  have : 2 / T = 2 * a ^ 6 := by rw [← w911673]; ring
  nlinarith

end w449496

theorem w877657 (hT : w648824.w841544 sc) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ)
    (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (w497336 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hle : Le w961946 ξ y δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (w448493 : v477383.v542217 ξ sc.G sc.G o) (hyR : v477383.v542217 y sc.G sc.G o)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (w813229 : ∀ P, Eqv (w558227 P)) (w716559 : ∀ P, Eqv (yp P)) (hξ : v922859 sc τ' ξ w558227 ε) (hy : v922859 sc τ' y yp ε) :
    sc.ω.w953472 (2 * ε + w648824.v670591 sc 1) fun P => w838105 (δ + 4 * ε + 4 * o + w648824.v670591 sc 1) (w558227 P) (yp P) := by
  classical
  have he : w648824.v670591 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z, w512847, -⟩ := w264918 ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : w131897 => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A : w131897 → ∀ α, ZMod (Q α) := fun o => (Z o).1 with w057948
  set X : w131897 → ∀ α, ZMod (q α) := fun o => (Z o).2 with w660390
  have w611673 : w369767 fun o => (A o, X o) := w512847
  have hA : w369767 A := w812984 w611673
  have hX : w369767 X := w949131 w611673
  have hA' : w369767 fun o => w961946 (A o) (X o) := (w176952.w509506 1 w611673).1
  have w190203 := hle.2 A X w611673
  have w116903 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := w448493 A hA
    exact dist_nonneg.trans hz
  have w592248 := w449496.w194281 hT.1 ho
  have hM := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω
    (w267412.w987357 w813229 hξ) (w267412.w987357 w716559 hy)) (w265831.w654986 (w448493 A hA) (hyR X hX)))
    (w265831.w654986 (w448493 _ hA') (hyR X hX))
  refine v052466.w953472.mono sc.ω hM ?_ ?_
  · rw [he]
    have h2 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  rintro P w572634 ⟨⟨⟨g1, g2⟩, r1⟩, r2⟩
  obtain ⟨-, w849025, w870515, w004449, w129952, w669738, w695223⟩ := w176952.w509506 ((P : ℕ) ^ sc.n) w611673
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have hm0 : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
  have w857782 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w251178 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.w174030]
  have hτ1 : τ' ≤ 1 := w925897.trans (sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le (by linarith)) w251178))
  have w363424 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have w307765 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have w772288 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [w307765 α])
  have w125084 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (w363424 α)]; nlinarith [hq α]
  have w710219 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (w363424 α) (w772288 α)).trans (w125084 α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [w307765 α])]; nlinarith [hQ α]
  refine w657994.w525558 (w813229 P) (w716559 P) w004449 ?_
  have d1 := g1 _ hA' _ (w657994.w082672 w004449) fun α => (w695223 α).trans (by linarith [w710219 α, w125084 α, hwr α])
  have d2 := g1 A hA w849025 (w812984 w004449) fun α => (w129952 α).trans (by linarith [w710219 α, w125084 α])
  have d3 := g2 X hX w870515 (w949131 w004449) fun α => (w669738 α).trans (by linarith [w125084 α])
  have w823203 : dist (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X)) (w.A.w420401 P (ξ.Y A ⊞₂ y.Y X)) ≤ δ :=
    (w.w429674 P _ _).trans (by rw [dist_comm]; exact w190203)
  rw [← (w.core P).w188693.dist_eq, Core.w046540, Core.w046540]
  set a' := w.A.w420401 P (ξ.Y fun o => w961946 (A o) (X o))
  set a := w.A.w420401 P (ξ.Y A)
  set b := w.A.w420401 P (y.Y X)
  set i' := (w.core P).v133105 (w558227 P fun o => w849025 o + w870515 o)
  set i := (w.core P).v133105 (w558227 P w849025)
  set j := (w.core P).v133105 (yp P w870515)
  have u1 := w903466.w933315 i' j a' b
  have w780697 := w903466.w933315 a b i j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have w915672 : dist j b = dist b j := dist_comm _ _
  have w905775 : dist (a' ⊞₂ b) (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X)) =
      dist (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X)) (a' ⊞₂ b) := dist_comm _ _
  have w791868 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
  linarith [dist_triangle (i' ⊞₂ j) (a' ⊞₂ b) (i ⊞₂ j),
    dist_triangle (a' ⊞₂ b) (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂ y.Y X))
      (w.A.w420401 P (ξ.Y A ⊞₂ y.Y X)) (i ⊞₂ j),
    dist_triangle (w.A.w420401 P (ξ.Y A ⊞₂ y.Y X)) (a ⊞₂ b) (i ⊞₂ j)]

theorem w894164 (hT : w648824.w841544 sc) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ)
    (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (w497336 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le w961946 ξ (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (w448493 : v477383.v542217 ξ sc.G sc.G o) (hyR : v477383.v542217 y sc.G sc.G o)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (w813229 : ∀ P, Eqv (w558227 P)) (w716559 : ∀ P, Eqv (yp P)) (hξ : v922859 sc τ' ξ w558227 ε) (hy : v922859 sc τ' y yp ε) :
    sc.ω.w953472 (2 * ε + w648824.v670591 sc 1) fun P => w838105 (δ + 4 * ε + 4 * o + w648824.v670591 sc 1) (w558227 P)
      (fun E => w381257 Finset.univ (fun α => θ • w851296 (w.core P).W' fun o => E o α) ⊞₂ yp P E) :=
  w788852.w746604 hT hτ w925897 w617200 hq hlq hQ w497336 θ hθ hle ho w448493 hyR w813229 w716559 hξ hy

end w920300.v359527
