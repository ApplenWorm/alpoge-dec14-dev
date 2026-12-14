module
public import P.M48164
public import P.M28366
public import P.M93660
public import P.M43040
public import P.M74020
public import P.M61645
public import P.M77644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w788852
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527
open w357961.w080701.w063112

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem w194281 {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    116 * o + 124 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w795835 : (1000 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (1000 : ℝ) ^ 6 ≤ 10 ^ 18).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos w404670 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast w404670.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast w404670.le]; congr 1; norm_num
  have w911673 : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast w404670.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have w189795 : a ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    have h1 : (1 / 1000 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have w860464 : 1 / T ≤ (1 / 1000 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) w795835
    linarith
  rw [h2]
  rw [h3] at ho
  have e1 : 124 / T = 124 * a ^ 6 := by rw [← w911673]; ring
  rw [e1]
  have hsq : 0 ≤ a ^ 2 := by positivity
  have w456038 : a ^ 3 ≤ a ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left w189795 hsq; nlinarith
  have w475049 : a ^ 6 ≤ a ^ 2 * (1 / 1000) := by
    have h4 : a ^ 4 ≤ 1 / 1000 := by
      have : a ^ 4 ≤ a := by
        have h1 : a ≤ 1 := by linarith
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le h1) ha0.le
          _ = a := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 hsq
    nlinarith
  nlinarith

theorem w746604 (hT : w648824.w841544 sc) {τ' : ℝ} (hτ : 0 < τ') (w925897 : τ' ≤ sc.τ)
    (w617200 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (w497336 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : w889322 w (∀ α, ZMod (Q α))} {y : w889322 w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le w961946 ξ (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (w448493 : v477383.v542217 ξ sc.G sc.G o) (hyR : v477383.v542217 y sc.G sc.G o)
    {w558227 yp : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (w813229 : ∀ P, Eqv (w558227 P)) (w716559 : ∀ P, Eqv (yp P)) (hξ : v922859 sc τ' ξ w558227 ε) (hy : v922859 sc τ' y yp ε) :
    sc.ω.w953472 (2 * ε + w648824.v670591 sc 1) fun P => w838105 (δ + 4 * ε + 4 * o + w648824.v670591 sc 1) (w558227 P)
      (fun E => w381257 Finset.univ (fun α => θ • w851296 (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  classical
  have he : w648824.v670591 sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z₀, w901225, -⟩ := w264918 (∀ α, ZMod (Q α)) (Z := fun _ : w131897 => (0 : ℕ)) ⟨∅, by intro x y _; rfl⟩
  have w116903 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := w448493 Z₀ w901225
    exact dist_nonneg.trans hz
  have w592248 := w194281 hT.1 ho
  have w857782 : (100 : ℝ) ≤ sc.T := sc.w487912
  have hM := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω
    (w267412.w987357 w813229 hξ) (w267412.w987357 w716559 hy))
    (w142571.w198258 hT w617200 hlq θ hθ ho w448493 hyR)
  refine v052466.w953472.mono sc.ω hM ?_ ?_
  · rw [he]
    have : (0 : ℝ) ≤ 124 / sc.T := by positivity
    have h2 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
    linarith
  rintro P w572634 ⟨⟨g1, g2⟩, rr⟩
  set m : ℕ := (P : ℕ) ^ sc.n with w358442
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P w572634).2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ sc.Y ^ sc.n := by
    rw [w358442]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) w768970 _
  have w251178 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.w174030]
  have hτ1 : τ' ≤ 1 := w925897.trans (sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le (by linarith)) w251178))
  have w363424 : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have w307765 : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have w772288 : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [w307765 α])
  have w125084 : ∀ α, (m : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (w363424 α)]; nlinarith [hq α]
  have w710219 : ∀ α, (m : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (w363424 α) (w772288 α)).trans (w125084 α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [w307765 α])]; nlinarith [hQ α]
  have w318450 : ∀ α, m ≤ q α := fun α => by
    have h1 : (m : ℝ) ≤ q α := by
      have := w125084 α
      rw [div_le_iff₀ (w363424 α)] at this
      nlinarith [w363424 α]
    exact_mod_cast h1
  have w253675 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast w772288 α
  have : NeZero m := ⟨by rw [w358442]; exact pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨A, X, w849025, w870515, T, w611673, hE, w129952, w669738, w695223, w460386, w399454, w384548, w496676⟩ :=
    w142571.w751975 (Q := Q) m w318450 w253675
  have hA : w369767 A := w812984 w611673
  have hX : w369767 X := w949131 w611673
  have hA' : w369767 fun o => w961946 (A o) (X o) := (w176952.w509506 1 w611673).1
  have hKP : ∃ a : w637941 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  refine w657994.w525558 (w813229 P) (w142571.w488947 θ (w716559 P)) hE ?_
  rw [w142571.w126179 hKP (w.core P) hE w460386 w399454 (w813229 P) (w716559 P) θ]
  have d1 := g1 _ hA' _ (w657994.w082672 hE) fun α => (w695223 α).trans (by linarith [w710219 α, w125084 α, hwr α])
  have d2 := g1 A hA w849025 (w812984 hE) fun α => (w129952 α).trans (by linarith [w710219 α, w125084 α])
  have d3 := g2 X hX w870515 (w949131 hE) fun α => (w669738 α).trans (by linarith [w125084 α])
  have w685942 := (w142571.w655912 (w.A.res P) hKP hX w399454 w384548 w496676 w318450 θ).trans
    (w142571.w639899 hT w617200 hlq (fun α => (w125084 α).trans (by linarith)) θ hθ)
  obtain ⟨r1, r2⟩ := rr A X w611673
  have w190203 := hle.2 A X w611673
  have w823203 : dist (w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂
      (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).Y X))
      (w.A.w420401 P (ξ.Y A ⊞₂ (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).Y X)) ≤ δ :=
    (w.w429674 P _ _).trans (by rw [dist_comm]; exact w190203)
  set w271790 := w392675 (w.A.res P) (fun α => v908891 (fun o => w870515 o α) (fun o => T o α)) (fun _ => θ)
  set w290106 := w392675 (w.A.res P) (fun α o => X o α) (fun _ => θ)
  set a' := w.A.w420401 P (ξ.Y fun o => w961946 (A o) (X o))
  set a := w.A.w420401 P (ξ.Y A)
  set b := w.A.w420401 P (y.Y X)
  set i' := (w.core P).v133105 (w558227 P fun o => w849025 o + w870515 o)
  set i := (w.core P).v133105 (w558227 P w849025)
  set j := (w.core P).v133105 (yp P w870515)
  have u1 := w903466.w933315 i' (w271790 ⊞₂ j) a' (w290106 ⊞₂ b)
  have w780697 := w903466.w933315 a (w290106 ⊞₂ b) i (w271790 ⊞₂ j)
  have w991243 := w903466.w933315 w271790 j w290106 b
  have u4 := w903466.w933315 w290106 b w271790 j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have w915672 : dist j b = dist b j := dist_comm _ _
  have w383179 : dist w290106 w271790 = dist w271790 w290106 := dist_comm _ _
  have w387345 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
  have w735590 : (0 : ℝ) < sc.T := by linarith
  set R' := w.A.w420401 P (ξ.Y (fun o => w961946 (A o) (X o)) ⊞₂
      (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).Y X) with hR'
  set R := w.A.w420401 P (ξ.Y A ⊞₂ (w889322.w883630 (w889322.v361912 fun _ : σ => w889322.w780036 θ) y).Y X) with hR
  have s1 : dist (i' ⊞₂ (w271790 ⊞₂ j)) (a' ⊞₂ (w290106 ⊞₂ b)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm w271790 w290106]
  have s2 : dist (a' ⊞₂ (w290106 ⊞₂ b)) R' ≤ 60 * o + 61 / sc.T := by rw [dist_comm]; exact r2
  have w624511 : dist R R' ≤ δ := by rw [dist_comm]; exact w823203
  have w886459 : dist R (a ⊞₂ (w290106 ⊞₂ b)) ≤ 60 * o + 61 / sc.T := r1
  have w407511 : dist (a ⊞₂ (w290106 ⊞₂ b)) (i ⊞₂ (w271790 ⊞₂ j)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm a i, dist_comm b j]
  rw [he]
  show dist (i' ⊞₂ (w271790 ⊞₂ j)) (i ⊞₂ (w271790 ⊞₂ j)) ≤ _
  have w456038 := dist_triangle (i' ⊞₂ (w271790 ⊞₂ j)) (a' ⊞₂ (w290106 ⊞₂ b)) (i ⊞₂ (w271790 ⊞₂ j))
  have w475049 := dist_triangle (a' ⊞₂ (w290106 ⊞₂ b)) R' (i ⊞₂ (w271790 ⊞₂ j))
  have w303567 := dist_triangle R' R (i ⊞₂ (w271790 ⊞₂ j))
  have w824431 := dist_triangle R (a ⊞₂ (w290106 ⊞₂ b)) (i ⊞₂ (w271790 ⊞₂ j))
  have w353047 : dist R' R ≤ δ := by rw [dist_comm]; exact w624511
  have w629055 : dist (i' ⊞₂ (w271790 ⊞₂ j)) (i ⊞₂ (w271790 ⊞₂ j)) ≤
      δ + 4 * ε + (120 * o + 124 / sc.T) := by
    have : (120 : ℝ) * o + 124 / sc.T = (60 * o + 61 / sc.T) + (60 * o + 61 / sc.T) + 2 / sc.T := by ring
    have w952356 : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  linarith

end w920300.v359527.w788852
