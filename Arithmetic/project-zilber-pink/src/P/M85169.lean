import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix

section w943908
variable {W : Type} [CommRing W]
open Polynomial
def w403562 (W : Type) [CommRing W] : W[X] →+* MvPowerSeries (Fin 1) W := eval₂RingHom MvPowerSeries.C (MvPowerSeries.X 0)
theorem w360868 (a : W) : w403562 W (C a) = MvPowerSeries.C a := eval₂_C _ _
theorem w568038 : w403562 W X = MvPowerSeries.X 0 := eval₂_X _ _
theorem v458770 (s : Fin 1 →₀ ℕ) : s = Finsupp.single 0 (s 0) := Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
theorem w614999 (q : W[X]) (s : Fin 1 →₀ ℕ) : MvPowerSeries.coeff s (w403562 W q) = q.coeff (s 0) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, coeff_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, w360868, w568038, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, coeff_C_mul,
      coeff_X_pow]
    congr 2
    exact propext ⟨fun e => by rw [e, Finsupp.single_eq_same], fun e => e ▸ v458770 s⟩
theorem w614018 : MvPowerSeries.constantCoeff.comp (w403562 W) = evalRingHom 0 := Polynomial.ringHom_ext (by simp [w360868]) (by simp [w568038])
def w603763 (p : ℕ) (σ : W →+* W) : W[X] →+* W[X] := eval₂RingHom (C.comp σ) (X ^ p)
theorem w682771 (p : ℕ) (σ : W →+* W) (q : W[X]) : (w603763 p σ q).natDegree ≤ q.natDegree * p := by
  rw [show w603763 p σ = (expand W p : W[X] →+* W[X]).comp (mapRingHom σ) from Polynomial.ringHom_ext (by simp [w603763]) (by simp [w603763])]
  exact (natDegree_expand p _).trans_le (Nat.mul_le_mul_right _ natDegree_map_le)
theorem w959146 (p : ℕ) (σ : W →+* W) : (evalRingHom 1).comp (w603763 p σ) = σ.comp (evalRingHom 1) :=
  Polynomial.ringHom_ext (by simp [w603763]) (by simp [w603763])
theorem w066322 {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (x : ∀ i, φ (.X i) = .X i ^ p) (c : ∀ a, φ (.C a) = .C (σ a)) : φ.comp (w403562 W) = (w403562 W).comp (w603763 p σ) :=
  Polynomial.ringHom_ext (by simp [w603763, w360868, c]) (by simp [w603763, w568038, x])
theorem w315291 {a : W} {f : MvPowerSeries (Fin 1) W} : .C a ∣ f ↔ ∀ j, a ∣ MvPowerSeries.coeff (Finsupp.single 0 j) f := by
  refine ⟨fun ⟨g, e⟩ j => ⟨_, by rw [e, MvPowerSeries.coeff_C_mul]⟩, fun h => ?_⟩
  choose g e using h
  exact ⟨fun s => g (s 0), MvPowerSeries.ext fun s => ((congrArg (MvPowerSeries.coeff · f) (v458770 s)).trans (e _)).trans
    (MvPowerSeries.coeff_C_mul s (fun s => g (s 0)) a).symm⟩
theorem v608709 {a : W} {q : W[X]} (h : .C a ∣ w403562 W q) : a ∣ q.eval 1 := by
  obtain ⟨g, rfl⟩ := (C_dvd_iff_dvd_coeff a q).2 fun j => by simpa [w614999] using w315291.1 h j
  simp
def v593690 (d : ℕ) (f : MvPowerSeries (Fin 1) W) : Prop := ∃ q : W[X], q.natDegree ≤ d ∧ w403562 W q = f
variable {d d' : ℕ} {f g : MvPowerSeries (Fin 1) W}
theorem w690429 : v593690 d f ↔ ∀ s : Fin 1 →₀ ℕ, d < s 0 → MvPowerSeries.coeff s f = 0 := by
  refine ⟨fun ⟨q, a, e⟩ s h => by rw [← e, w614999, coeff_eq_zero_of_natDegree_lt (a.trans_lt h)], fun h =>
    ⟨∑ j ∈ Finset.range (d + 1), monomial j (MvPowerSeries.coeff (Finsupp.single 0 j) f), natDegree_sum_le_of_forall_le _ _ fun j a =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 a)), MvPowerSeries.ext fun s => ?_⟩⟩
  simp only [w614999, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with a
  · rw [← v458770]
  · exact (h s (by omega)).symm
theorem v593690.mono (a : v593690 d f) (h : d ≤ d') : v593690 d' f := a.imp fun _ b => ⟨b.1.trans h, b.2⟩
theorem w577482 (a : W) : v593690 d (.C a : MvPowerSeries (Fin 1) W) := ⟨C a, by simp, w360868 a⟩
theorem w225023 (a : ℤ) : v593690 d (a : MvPowerSeries (Fin 1) W) := ⟨a, by simp, map_intCast _ a⟩
theorem v593690.add (a : v593690 d f) (b : v593690 d g) : v593690 d (f + g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q + q', natDegree_add_le_of_degree_le a b, by rw [map_add, e, e']⟩
theorem v593690.mul (a : v593690 d f) (b : v593690 d' g) : v593690 (d + d') (f * g) :=
  let ⟨q, a, e⟩ := a; let ⟨q', b, e'⟩ := b; ⟨q * q', natDegree_mul_le_of_le a b, by rw [map_mul, e, e']⟩
theorem w546397 {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, v593690 d (u i)) : v593690 d (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => v593690.add) (by simpa using w225023 0) fun i _ => h i
theorem w818543 {ι : Type} (s : Finset ι) {u : ι → MvPowerSeries (Fin 1) W} (h : ∀ i, v593690 d (u i)) : v593690 (s.card * d) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w225023 1
  | insert i s a ih => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, add_comm, add_mul, one_mul]; exact (h i).mul ih
theorem v593690.v099498 {p : ℕ} {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W}
    (e : φ.comp (w403562 W) = (w403562 W).comp (w603763 p σ)) (a : v593690 d f) (N : ℕ) : v593690 (d * p ^ N) ((φ ^ N) f) := by
  induction N with
  | zero => simpa using a
  | succ N ih =>
    obtain ⟨q, b, c⟩ := ih
    exact ⟨w603763 p σ q, (w682771 p σ q).trans (by rw [pow_succ, ← mul_assoc]; exact Nat.mul_le_mul_right _ b), by
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ← c]; exact (RingHom.congr_fun e q).symm⟩
variable {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin 1) W)}
theorem w288762 (a : ∀ i j, v593690 d (M i j)) (b : ∀ i j, v593690 d' (M' i j)) (i j) : v593690 (d + d') ((M * M') i j) :=
  w546397 Finset.univ fun k => (a i k).mul (b k j)
theorem w372316 (a : ∀ i j, v593690 d (M i j)) : v593690 (n * d) M.det := by
  rw [det_apply']
  exact w546397 _ fun σ => by simpa using (w225023 (d := 0) _).mul (w818543 Finset.univ fun i => a (σ i) i)
theorem w076255 (a : ∀ i j, v593690 d (M i j)) (i j) : v593690 (n * d) (M.adjugate i j) := by
  rw [adjugate_apply]
  refine w372316 fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using w225023 1, by simpa using w225023 0, a u v]
theorem w886147 {q : W[X]} : v593690 d (w403562 W q) ↔ q.natDegree ≤ d := ⟨fun h => natDegree_le_iff_coeff_eq_zero.2 fun j a => by
  simpa [w614999] using w690429.1 h (Finsupp.single 0 j) (by simpa using a), fun h => ⟨q, h, rfl⟩⟩
end w943908

theorem w733495 {k : Type} [Field k] {n : ℕ} (S : Fin n → Prop) [DecidablePred S] {d : Fin n → k} {P g κ κ' : Matrix (Fin n) (Fin n) k}
    (hP : P = diagonal fun i => if S i then 1 else 0) (hg : IsUnit g.det) (h : IsUnit κ.det) (h' : IsUnit κ'.det)
    (z : ∀ i j, κ' i j = 0 → κ i j = 0) (e : P * g * κ = κ' * diagonal d) :
    IsUnit ((P * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have a : ∀ i, ¬ S i → ∀ j, (κ * diagonal d⁻¹ * κ'⁻¹ : Matrix _ _ k) i j = 0 := fun i s j => (mul_apply ..).trans <| Finset.sum_eq_zero fun c _ => by
    have := congrFun₂ e i c
    rw [mul_assoc, hP, diagonal_mul, ite_eq_right s, zero_mul, mul_diagonal, eq_comm, mul_eq_zero] at this
    rw [mul_diagonal]
    rcases this with t | t
    · rw [z _ _ t, zero_mul, zero_mul]
    · rw [Pi.inv_apply, t, _root_.inv_zero, mul_zero, zero_mul]
  have b : P * g * (κ * diagonal d⁻¹ * κ'⁻¹) * P = P := by
    have : diagonal d * diagonal d⁻¹ * diagonal d = diagonal d := by
      simp only [diagonal_mul_diagonal]; congr; ext i; exact mul_inv_mul_cancel _
    rw [← mul_nonsing_inv_cancel_right (g * κ) (_ * P) (det_mul g κ ▸ hg.mul h), mul_assoc _ P, ← mul_assoc P, ← mul_assoc (P * g),
      ← mul_assoc (P * g), e, mul_assoc _ κ'⁻¹, nonsing_inv_mul_cancel_left _ _ h', mul_assoc κ', mul_assoc κ', this, ← e, mul_assoc P,
      mul_nonsing_inv_cancel_right _ _ (det_mul g κ ▸ hg.mul h)]
  refine isUnit_det_of_right_inverse (B := (κ * diagonal d⁻¹ * κ'⁻¹).submatrix (fun i : {i // S i} => i.1) fun i => i.1) (Matrix.ext fun i j => ?_)
  have c := congrFun₂ b i j
  generalize κ * diagonal d⁻¹ * κ'⁻¹ = M at a c
  generalize P * g = G at c
  rw [hP, mul_diagonal, ite_eq_left j.2, mul_one, mul_apply, ← Fintype.sum_subtype_add_sum_subtype S,
    Finset.sum_eq_zero (f := fun i : {i // ¬ S i} => _) fun b _ => by rw [a _ b.2, mul_zero], add_zero] at c
  refine c.trans ?_
  by_cases q : i = j
  · subst q; simp [i.2]
  · rw [one_apply_ne q, diagonal_apply_ne _ (Subtype.val_injective.ne q)]
theorem w181041 {W K : Type} [CommRing W] [IsLocalRing W] [CommRing K] {ι : W →+* K} (hι : Function.Injective ι) (σ : W →+* W) {n : ℕ}
    (S : Fin n → Prop) [DecidablePred S] {u : Fin n → W} {d : Fin n → K} {g κ : Matrix (Fin n) (Fin n) W} (u1 : ∀ i, S i → u i = 1)
    (u0 : ∀ i, ¬ S i → ¬ IsUnit (u i)) (hg : IsUnit g.det) (h : IsUnit κ.det)
    (e : (diagonal u * g * κ).map ι = (κ.map σ).map ι * diagonal d) :
    IsUnit ((diagonal u * g).submatrix (fun i : {i // S i} => i.1) fun i => i.1).det := by
  have h' : IsUnit (κ.map σ).det := σ.map_det κ ▸ h.map σ
  have D : ((κ.map σ)⁻¹ * (diagonal u * g * κ)).IsDiag := fun i j q => hι (by
    rw [← map_apply (f := ι), Matrix.map_mul, e, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ h', Matrix.map_one _ (map_zero ι) (map_one ι),
      one_mul, diagonal_apply_ne _ q, map_zero])
  let ρ := IsLocalRing.residue W
  have E := congrArg (·.map ρ) (mul_nonsing_inv_cancel_left _ (diagonal u * g * κ) h').symm
  rw [← D.diagonal_diag] at E
  simp only [Matrix.map_mul, diagonal_map (map_zero ρ)] at E
  refine isUnit_of_map_unit ρ _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, diagonal_map (map_zero ρ)]
  refine w733495 S (congrArg _ (funext fun i => ?_)) (ρ.map_det g ▸ hg.map ρ) (ρ.map_det κ ▸ h.map ρ) (ρ.map_det (κ.map σ) ▸ h'.map ρ) (fun i j z => ?_) E
  · split_ifs with s
    · rw [u1 i s, map_one]
    · exact (IsLocalRing.residue_eq_zero_iff _).2 (u0 i s)
  · exact (IsLocalRing.residue_eq_zero_iff _).2 fun t => (IsLocalRing.residue_eq_zero_iff _).1 z (t.map σ)

theorem v453658 {G P : Type} [Group G] [Group P] (c : G →* P) (e0 e1 : P →* G) (h0 : ∀ x, e0 (c x) = x) (h1 : ∀ x, e1 (c x) = x)
    (K T : Subgroup G) (L : Subgroup P) (w067778 : ∀ x ∈ K, c x ∈ L) (eL : ∀ x ∈ L, e1 x ∈ K) (σ : G →* G) (w821985 : ∀ x, σ x ∈ K ↔ x ∈ K)
    (w605006 : ∀ x ∈ T, σ x ∈ T) {μ ν μ' η g g' k₁ k₂ k₀ k j : G} {U V : P} (s : σ μ = μ ∧ σ ν = ν ∧ σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : g ∈ K ∧ k₁ ∈ K ∧ k₂ ∈ K) (m₀ : k₀ ∈ K ∧ ν⁻¹ * k₀ * ν ∈ K) (mk : k ∈ K ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ K)
    (w353001 : j ∈ K ∧ ν⁻¹ * j * ν ∈ K) (mU : U ∈ L ∧ (c ν)⁻¹ * U * c ν ∈ L) (w575652 : V ∈ L ∧ (c (ν * μ'))⁻¹ * V * c (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ e1 U ∈ T ∧ e1 V ∈ T) (w465394 : η = k₁ * ν * k₂) (w926895 : η⁻¹ * (g⁻¹ * μ) * σ η = g'⁻¹ * μ)
    (E2 : k₁⁻¹ * (g⁻¹ * μ) * σ k₁ = k₀ * σ k * μ' * σ j) (w647341 : e0 U = (j * k₀)⁻¹) (w105420 : e0 V = k) :
    ∃ α ∈ L, ∃ β ∈ L, ∃ α' ∈ L, ∃ β' ∈ L, e0 α = 1 ∧ e0 β = 1 ∧ α' = (c η)⁻¹ * α * c η ∧ β' = (c (μ * η))⁻¹ * β * c (μ * η) ∧
      (∃ a b, α = c a * U * c b) ∧ (∃ a b, β = c a * V * c b) ∧ (∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * ((σ (e1 β))⁻¹ * g * e1 α) * κ = σ κ * D) ∧
      ∃ κ ∈ K, ∃ D ∈ T, μ⁻¹ * (g' * e1 α' * (e1 β')⁻¹) * κ = σ κ * D := by
  obtain ⟨s1, s2, w624511⟩ := s
  have eg : g = μ * σ k₁ * (k₀ * σ k * μ' * σ j)⁻¹ * k₁⁻¹ := by rw [← E2]; group
  have w022793 : g' = μ * (η⁻¹ * (g⁻¹ * μ) * σ η)⁻¹ := by rw [w926895]; group
  have y : μ * k₁ * j⁻¹ * μ'⁻¹ ∈ K := (w821985 _).1 (by
    convert mul_mem (mul_mem (mul_mem m.1 m.2.1) m₀.1) ((w821985 k).2 mk.1) using 1
    simp only [map_mul, map_inv, s1, w624511, eg]; group)
  have b' : (c (μ * η))⁻¹ * (c (μ * k₁ * j⁻¹ * μ'⁻¹ * k⁻¹) * V * c (μ * k₁ * j⁻¹ * μ'⁻¹)⁻¹) * c (μ * η) ∈ L := by
    convert mul_mem (mul_mem (w067778 _ (mul_mem (inv_mem (mul_mem w353001.2 m.2.2)) (inv_mem mk.2))) w575652.2) (w067778 _ (mul_mem w353001.2 m.2.2)) using 1
    simp only [← cm, w465394, map_mul, map_inv]; group
  have D := mul_mem (mul_mem (inv_mem t.2.1) (inv_mem (w605006 _ t.2.2.2))) t.2.2.1
  refine ⟨c (k₁ * k₀) * U * c (j * k₁⁻¹), mul_mem (mul_mem (w067778 _ (mul_mem m.2.1 m₀.1)) mU.1) (w067778 _ (mul_mem w353001.1 (inv_mem m.2.1))), _,
    mul_mem (mul_mem (w067778 _ (mul_mem y (inv_mem mk.1))) w575652.1) (w067778 _ (inv_mem y)), _, ?_, _, b', ?_, ?_, rfl, rfl, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩,
    ⟨_, mul_mem m.2.1 (inv_mem w353001.1), _, D, ?_⟩, _, mul_mem (eL _ b') (inv_mem (mul_mem w353001.2 m.2.2)), _,
    mul_mem (mul_mem (inv_mem t.1) D) t.1, ?_⟩
  · convert mul_mem (mul_mem (w067778 _ (mul_mem (inv_mem m.2.2) m₀.2)) mU.2) (w067778 _ (mul_mem w353001.2 m.2.2)) using 1
    simp only [w465394, map_mul, map_inv]; group
  · simp only [map_mul, map_inv, h0, w647341]; group
  · simp only [map_mul, map_inv, h0, w105420]; group
  · simp only [map_mul, map_inv, h1, s1, w624511, eg]; group
  · simp only [map_mul, map_inv, h1, s1, s2, w624511, w022793, eg, w465394]; group

section Core
open Polynomial
variable {n : ℕ} {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
abbrev w988684 (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
def w204465 (f : R →+* S) : (w988684 n R)ˣ →* (w988684 n S)ˣ := Units.map f.mapMatrix.toMonoidHom
theorem w312448 (f : R →+* S) (x : (w988684 n R)ˣ) : (w204465 f x).1 = x.1.map f := rfl
theorem v817012 {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : w988684 n R) :
    (x.map f).map g = (x.map f').map g' := Matrix.ext fun i j => RingHom.congr_fun e (x i j)
theorem w720141 {f : R →+* S} {g : S →+* S'} {f' : R →+* R'} {g' : R' →+* S'} (e : g.comp f = g'.comp f') (x : (w988684 n R)ˣ) :
    w204465 g (w204465 f x) = w204465 g' (w204465 f' x) := Units.ext (v817012 e x.1)
theorem w775800 (a : R) (x : (w988684 n R)ˣ) : w204465 (evalRingHom a) (w204465 C x) = x := Units.ext (Matrix.ext fun _ _ => eval_C)
theorem w088589 (ι : R →+* S) (a : R) : (evalRingHom (ι a)).comp (mapRingHom ι) = ι.comp (evalRingHom a) :=
  Polynomial.ringHom_ext (by simp) (by simp)
theorem w937859 (f : R →+* S) (a : R) (x : w988684 n R) : (a • x).map f = f a • x.map f := Matrix.ext fun _ _ => map_mul f _ _
def w933418 (d : ℕ) (x : w988684 n R[X]) : Prop := ∀ i j, (x i j).natDegree ≤ d
theorem w933418.v201174 {d} {x : w988684 n R[X]} (a : w933418 d x) (i j) : v593690 d (x.map (w403562 R) i j) := w886147.2 (a i j)
theorem w933418.mul {d d'} {x y : w988684 n R[X]} (a : w933418 d x) (b : w933418 d' y) : w933418 (d + d') (x * y) := fun i j =>
  w886147.1 (congrFun₂ (Matrix.map_mul (L := x) (M := y) (f := w403562 R)) i j ▸ w288762 a.v201174 b.v201174 i j :)
theorem w229211 (x : w988684 n R) : w933418 0 (x.map C) := fun _ _ => (natDegree_C _).le
theorem w933418.v337716 {d} {x : (w988684 n R[X])ˣ} (h : w933418 d x.1) (a b : (w988684 n R)ˣ) : w933418 d (w204465 C a * x * w204465 C b).1 := by
  simpa [w312448] using ((w229211 a.1).mul h).mul (w229211 b.1)
theorem w933418.v308409 [IsDomain R] {d} {x : (w988684 n R[X])ˣ} (h : w933418 d x.1) : w933418 (n * d) x⁻¹.1 := fun i j => by
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 (isUnits_det_units x).ringInverse
  rw [coe_units_inv, inv_def, Matrix.smul_apply, ← e]
  exact (natDegree_C_mul_le _ _).trans (w886147.1 (congrFun₂ ((w403562 R).map_adjugate x.1) i j ▸ w076255 h.v201174 i j :))
theorem w933418.v376620 {ι : R →+* S} (hι : Function.Injective ι) {d} {x : (w988684 n R[X])ˣ} (h : w933418 d (w204465 (mapRingHom ι) x).1) : w933418 d x.1 :=
  fun i j => (natDegree_map_eq_of_injective hι _).ge.trans (h i j)

variable {W K : Type} [CommRing W] [Field K] {ι : W →+* K} (hι : Function.Injective ι)
include hι
theorem w966848 {a : (w988684 n W[X])ˣ} (h : w204465 (evalRingHom 0) (w204465 (mapRingHom ι) a) = 1) :
    (a.1.map (w403562 W)).map MvPowerSeries.constantCoeff = 1 := Matrix.map_injective hι (by
  have := congrArg Units.val ((w720141 (w088589 ι 0) a).symm.trans (map_zero ι ▸ h))
  rw [← w614018] at this
  exact this.trans (Matrix.map_one _ (map_zero ι) (map_one ι)).symm)
theorem w358394 {a a' : (w988684 n W[X])ˣ} {ξ : (w988684 n K)ˣ} {x : w988684 n W} {s : K} (e : x.map ι = s • ξ⁻¹.1)
    (h : w204465 (mapRingHom ι) a' = (w204465 C ξ)⁻¹ * w204465 (mapRingHom ι) a * w204465 C ξ) :
    a'.1.map (w403562 W) * x.map MvPowerSeries.C = x.map MvPowerSeries.C * a.1.map (w403562 W) := by
  have : a'.1 * x.map C = x.map C * a.1 := Matrix.map_injective (f := mapRingHom ι) (Polynomial.map_injective ι hι) (by
    have h := congrArg Units.val (mul_inv_eq_iff_eq_mul.2 h)
    rw [← map_inv] at h
    simp only [Matrix.map_mul]
    rw [v817012 (f' := ι) (g' := C) (RingHom.ext fun _ => map_C ι), e, w937859, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ h)
  simpa only [Matrix.map_mul, Matrix.map_map, Function.comp_def, w360868] using congrArg (·.map (w403562 W)) this
variable [IsLocalRing W] {σ₀ : W →+* W} {σ : K →+* K} (hσ : σ.comp ι = ι.comp σ₀) {p : ℕ} (hp : ¬ IsUnit (p : W))
  (Q : Fin n → Prop) [DecidablePred Q] {u : Fin n → W} (u1 : ∀ i, Q i → u i = 1) (u0 : ∀ i, ¬ Q i → ¬ IsUnit (u i))
  {μ : (w988684 n K)ˣ} (hμ : (diagonal u).map ι = (p : K) • μ⁻¹.1)
include hσ hp u1 u0 hμ
theorem v840495 {x : (w988684 n W[X])ˣ} {κ : (w988684 n W)ˣ} {D : (w988684 n K)ˣ} (hD : ∃ d, D.1 = diagonal d)
    (e : μ⁻¹ * w204465 ι (w204465 (evalRingHom 1) x) * w204465 ι κ = w204465 σ (w204465 ι κ) * D) : ¬ (p : MvPowerSeries (Fin 1) W) ∣
      (((diagonal u).map MvPowerSeries.C * x.1.map (w403562 W) : w988684 n _).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det := fun h => by
  obtain ⟨d, hD⟩ := hD
  refine hp (isUnit_of_dvd_unit ?_ (w181041 hι σ₀ Q (d := (p : K) • d) u1 u0 (isUnits_det_units (w204465 (evalRingHom 1) x)) (isUnits_det_units κ) ?_))
  · have := v608709 (a := (p : W)) (q := (((diagonal u).map C * x.1).submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) (by
      simpa only [map_natCast, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, Matrix.map_map, Function.comp_def,
        w360868] using h)
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul] at this
    convert this using 4
    exacts [Matrix.ext fun _ _ => eval_C.symm, rfl]
  · rw [Matrix.map_mul, Matrix.map_mul, hμ, diagonal_smul, ← hD, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← v817012 hσ]
    exact congrArg (fun z : (w988684 n K)ˣ => (p : K) • z.1) e
theorem v537254 {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (hφ : φ.comp (w403562 W) = (w403562 W).comp (w603763 p σ₀))
    (𝒜 : w988684 n (MvPowerSeries (Fin 1) W) → Prop) (𝒦 T : Subgroup (w988684 n K)ˣ) (L : Subgroup (w988684 n K[X])ˣ)
    (w988597 : ∀ x ∈ 𝒦, ∃ y, w204465 ι y = x) (lL : ∀ x ∈ L, ∃ y, 𝒜 (y.1.map (w403562 W)) ∧ w204465 (mapRingHom ι) y = x) (w864910 : ∀ x ∈ T, ∃ d, x.1 = diagonal d)
    (w067778 : ∀ x ∈ 𝒦, w204465 C x ∈ L) (eL : ∀ x ∈ L, w204465 (evalRingHom 1) x ∈ 𝒦) (w821985 : ∀ x, w204465 σ x ∈ 𝒦 ↔ x ∈ 𝒦) (w605006 : ∀ x ∈ T, w204465 σ x ∈ T)
    {ν μ' η k₁ k₂ k₀ k j : (w988684 n K)ˣ} {g g' : (w988684 n W)ˣ} {U V : (w988684 n K[X])ˣ} {γ : w988684 n W} {z : K} {c : ℕ} (hγ : γ.map ι = z • η⁻¹.1)
    (s : w204465 σ μ = μ ∧ w204465 σ ν = ν ∧ w204465 σ μ' = μ') (cm : μ' * ν = ν * μ')
    (m : w204465 ι g ∈ 𝒦 ∧ k₁ ∈ 𝒦 ∧ k₂ ∈ 𝒦) (m₀ : k₀ ∈ 𝒦 ∧ ν⁻¹ * k₀ * ν ∈ 𝒦) (mk : k ∈ 𝒦 ∧ (ν * μ')⁻¹ * k * (ν * μ') ∈ 𝒦)
    (w353001 : j ∈ 𝒦 ∧ ν⁻¹ * j * ν ∈ 𝒦) (mU : U ∈ L ∧ (w204465 C ν)⁻¹ * U * w204465 C ν ∈ L) (w575652 : V ∈ L ∧ (w204465 C (ν * μ'))⁻¹ * V * w204465 C (ν * μ') ∈ L)
    (t : ν ∈ T ∧ μ' ∈ T ∧ w204465 (evalRingHom 1) U ∈ T ∧ w204465 (evalRingHom 1) V ∈ T) (w465394 : η = k₁ * ν * k₂)
    (w926895 : η⁻¹ * ((w204465 ι g)⁻¹ * μ) * w204465 σ η = (w204465 ι g')⁻¹ * μ) (E2 : k₁⁻¹ * ((w204465 ι g)⁻¹ * μ) * w204465 σ k₁ = k₀ * w204465 σ k * μ' * w204465 σ j)
    (w647341 : w204465 (evalRingHom 0) U = (j * k₀)⁻¹) (w105420 : w204465 (evalRingHom 0) V = k) (w116464 : w933418 c U.1) (w285140 : w933418 c V.1)
    {Δ : w988684 n (MvPowerSeries (Fin 1) W)} (hΔ : (diagonal u).map MvPowerSeries.C = Δ) :
    ∃ α α' β β' G G' : w988684 n (MvPowerSeries (Fin 1) W), (∀ x ∈ ({α, α', β, β'} : Set _), 𝒜 x ∧ x.map MvPowerSeries.constantCoeff = 1) ∧
      α' * γ.map MvPowerSeries.C = γ.map MvPowerSeries.C * α ∧ β' * (γ.map MvPowerSeries.C * Δ) = γ.map MvPowerSeries.C * Δ * β ∧
      G = Δ * ((β.map φ)⁻¹ * g.1.map MvPowerSeries.C * α) ∧ G' * β' = (diagonal u * g'.1).map MvPowerSeries.C * α' ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (¬ (p : MvPowerSeries (Fin 1) W) ∣ (G'.submatrix (fun i : {i // Q i} => i.1) fun i => i.1).det) ∧
      (∀ i j, v593690 (n * c * p + c) (G i j)) ∧ ∀ i j, v593690 c ((β' * γ.map MvPowerSeries.C : w988684 n _) i j) := by
  obtain ⟨α, a1, β, w747348, α', a2, β', w583709, a3, w462446, w560602, w810668, ⟨x1, w838305, w531508⟩, ⟨w223984, y2, w623347⟩, ⟨κ, w456038, D, d1, h1⟩, κ', w475049, D', d2, h2⟩ :=
    v453658 (w204465 C) _ _ (w775800 0) (w775800 1) 𝒦 T L w067778 eL (w204465 σ) w821985 w605006 s cm m m₀ mk w353001 mU w575652 t w465394 w926895 E2 w647341 w105420
  obtain ⟨α, w142267, rfl⟩ := lL _ a1
  obtain ⟨β, w331617, rfl⟩ := lL _ w747348
  obtain ⟨α', a7, rfl⟩ := lL _ a2
  obtain ⟨β', w709898, rfl⟩ := lL _ w583709
  obtain ⟨κ, rfl⟩ := w988597 _ w456038
  obtain ⟨κ', rfl⟩ := w988597 _ w475049
  subst hΔ
  have q : ∀ x : (w988684 n W[X])ˣ, w204465 (evalRingHom 1) (w204465 (mapRingHom ι) x) = w204465 ι (w204465 (evalRingHom 1) x) := map_one ι ▸ w720141 (w088589 ι 1)
  have r : ∀ x : w988684 n W, (x.map C).map (w403562 W) = x.map MvPowerSeries.C := fun _ => Matrix.ext fun _ _ => w360868 _
  have w355749 := (w623347 ▸ w285140.v337716 w223984 y2 :)
  refine ⟨α.1.map (w403562 W), α'.1.map (w403562 W), β.1.map (w403562 W), β'.1.map (w403562 W), _, _, ?_, w358394 hι hγ w560602, ?_, ?_, ?_,
    v840495 hι hσ hp Q u1 u0 hμ (x := (w204465 (w603763 p σ₀) β)⁻¹ * w204465 C g * α) (κ := κ) (w864910 _ d1) ?_,
    v840495 hι hσ hp Q u1 u0 hμ (x := w204465 C g' * α' * β'⁻¹) (κ := κ') (w864910 _ d2) ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨w142267, w966848 hι a3⟩, ⟨a7, w966848 hι (by simp [w560602, a3])⟩, ⟨w331617, w966848 hι w462446⟩, ⟨w709898, w966848 hι (by simp [w810668, w462446])⟩]
  · rw [← Matrix.map_mul]
    exact w358394 hι (s := z * p) (by rw [Matrix.map_mul, hγ, hμ, smul_mul_smul_comm, _root_.mul_inv_rev, Units.val_mul]) w810668
  · rw [v817012 hφ, ← r g, ← w312448, ← w312448, ← w312448, ← coe_units_inv, map_mul, map_mul, map_inv]; rfl
  · rw [mul_assoc, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, Matrix.map_mul, w312448, r, Matrix.map_mul, mul_assoc]
  · simpa only [map_mul, map_inv, w775800, q, w720141 (w959146 p σ₀), w720141 hσ] using h1
  · simpa only [map_mul, map_inv, w775800, q] using h2
  · rw [← r, ← Matrix.map_mul, ← map_inv]
    have := (w229211 (diagonal u)).mul ((w933418.mul (x := (w204465 (w603763 p σ₀) β⁻¹).1) (fun i j => (w682771 p σ₀ _).trans
      (Nat.mul_le_mul_right p (w933418.v376620 hι (map_inv (w204465 (mapRingHom ι)) β ▸ w355749.v308409) i j))) (w229211 g.1)).mul (w933418.v376620 hι (w531508 ▸ w116464.v337716 x1 w838305)))
    rw [zero_add] at this
    exact this.v201174
  · rw [← r, ← Matrix.map_mul]
    exact ((w933418.v376620 hι (by rw [w810668, ← map_inv]; exact w355749.v337716 _ _)).mul (w229211 γ)).v201174
end Core

section w199437
variable {S O : Type} [CommRing S] [CommRing O] (ι : S →+* O) {n : ℕ}
theorem val {p : ℕ} (sat : ∀ a, (p : O) ∣ ι a → (p : S) ∣ a) (r : IsRegular (p : O)) (hp : ¬ IsUnit (p : O)) {δ : S} {k : ℕ}
    (h : ι δ ∣ p ^ k) : ∃ (a : ℕ) (s : S), δ = p ^ a * s ∧ ¬ (p : S) ∣ s ∧ ∀ y, ι δ * (p * y) ∈ ι.range → ι s * y ∈ ι.range := by
  classical
  have q : ∀ (a : ℕ) (y : O), p ^ a * y ∈ ι.range → y ∈ ι.range := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rintro y ⟨v, e⟩
      rw [pow_succ', mul_assoc] at e
      obtain ⟨v, rfl⟩ := sat v ⟨_, e⟩
      exact ih y ⟨v, r.left (by simpa using e)⟩
  have ex : ∃ a, ¬ (p : S) ^ (a + 1) ∣ δ := ⟨k, fun e => hp (isUnit_of_dvd_one (by
    obtain ⟨v, e⟩ := (map_dvd ι e).trans h
    exact ⟨v, (r.pow k).left (by simpa [pow_succ, mul_assoc] using e)⟩))⟩
  obtain ⟨s, e⟩ : (p : S) ^ Nat.find ex ∣ δ := by
    rcases h : Nat.find ex with _ | a
    · simp
    · exact not_not.1 (Nat.find_min ex (by omega))
  refine ⟨_, s, e, fun t => Nat.find_spec ex (by rw [pow_succ]; exact (mul_dvd_mul_left _ t).trans e.symm.dvd), fun y t => q (Nat.find ex + 1) _ ?_⟩
  generalize Nat.find ex = a at e
  convert t using 1
  rw [e, map_mul, map_pow, map_natCast]; ring
theorem w627130 {P A : Matrix (Fin n) (Fin n) S} {h : Fin n → S} {P' E f : Matrix (Fin n) (Fin n) O} {z : Fin n → O} {d : O} (hP : P.map ι = P')
    (PP : P' * P' = P') (w612598 : E * P' = P') (w730869 : E *ᵥ (ι ∘ h) = ι ∘ h + -z) (w495851 : P' *ᵥ z = z) (w284578 : P' *ᵥ (ι ∘ h) = 0)
    (k : P' * (A.map ι * E) * P' = P' * (A.map ι * E)) (kf : A.map ι * E * f = d • 1) :
    ι (P * A * P + (1 - P)).det ∣ d ^ n ∧ ∀ i, ι (P * A * P + (1 - P)).det * z i ∈ ι.range := by
  have k' : P' * A.map ι * P' = P' * (A.map ι * E) := by rw [← k, ← mul_assoc, mul_assoc _ E, w612598]
  have c : (P * A * P + (1 - P)).map ι = P' * A.map ι * P' + (1 - P') := by
    rw [← hP]; simp only [← RingHom.mapMatrix_apply, map_add, map_sub, map_mul, map_one]
  constructor
  · refine ⟨(P' * f * P' + d • (1 - P')).det, ?_⟩
    rw [RingHom.map_det, ← det_mul, RingHom.mapMatrix_apply, c, show d ^ n = (d • (1 : Matrix (Fin n) (Fin n) O)).det by simp]
    congr
    simp only [add_mul, mul_add, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc, PP, mul_assoc _ P' P']
    rw [k', mul_assoc P', kf]
    simp [smul_sub, PP]
  · intro i
    have e : (P * A * P + (1 - P)).map ι *ᵥ z = (P * A).map ι *ᵥ (ι ∘ h) := by
      have := congrArg (· *ᵥ (ι ∘ h)) k
      simp only [← mulVec_mulVec, w284578, w730869, mulVec_zero, mulVec_add, mulVec_neg] at this
      rw [c, Matrix.map_mul, hP]
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, w495851, one_mulVec, sub_self, add_zero]
      exact (add_neg_eq_zero.1 this.symm).symm
    generalize P * A * P + (1 - P) = B at e
    refine ⟨((B.adjugate * (P * A)) *ᵥ h) i, ?_⟩
    rw [ι.map_mulVec, Matrix.map_mul, ← mulVec_mulVec, ← e, mulVec_mulVec, ← Matrix.map_mul, adjugate_mul, w937859,
      Matrix.map_one _ (map_zero ι) (map_one ι), smul_mulVec, one_mulVec]
    rfl
end w199437

section w803312
variable {W : Type} [CommRing W] {n p : ℕ}
theorem w153437 {I : Ideal W} (m : I.IsMaximal) (j : I ≤ Ideal.jacobson ⊥) {a : W} (h : a ∉ I) : IsUnit a := by
  obtain ⟨y, i, b, e⟩ := m.exists_inv h
  exact isUnit_of_mul_isUnit_right (x := y) (by convert Ideal.mem_jacobson_bot.1 (j b) (-1) using 1; linear_combination e)
theorem w990299 {d : ℕ} (P : w988684 n W) {P' A : w988684 n (MvPowerSeries (Fin 1) W)} (e : P.map MvPowerSeries.C = P') (h : ∀ i j, v593690 d (A i j)) :
    v593690 (n * d) (P' * A * P' + (1 - P')).det := w372316 fun i j => by
  have a : ∀ i j, v593690 0 (P' i j) := fun i j => e ▸ w577482 _
  have b : 1 - P' = (1 - P).map MvPowerSeries.C := by rw [← e]; simp only [← RingHom.mapMatrix_apply, map_sub, map_one]
  exact ((w288762 (w288762 a h) a i j).mono (by omega)).add (b ▸ w577482 _)
theorem w350803 (r : IsRegular (p : W)) {D a j : ℕ} {s : MvPowerSeries (Fin 1) W} (h : v593690 D ((p : MvPowerSeries (Fin 1) W) ^ a * s))
    (k : ¬ (p : W) ∣ MvPowerSeries.coeff (Finsupp.single 0 j) s) : j ≤ D := not_lt.1 fun c => k (by
  have := w690429.1 h (Finsupp.single 0 j) (by simpa using c)
  rw [← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul, (r.pow a).left.mul_left_eq_zero_iff] at this
  exact this ▸ dvd_zero _)
theorem w827519 {σ : W →+* W} {φ : MvPowerSeries (Fin 1) W →+* MvPowerSeries (Fin 1) W} (e : φ.comp (w403562 W) = (w403562 W).comp (w603763 p σ)) (h : 2 ≤ p)
    {c : ℕ} {G Γ : w988684 n (MvPowerSeries (Fin 1) W)} (I : ℕ → w988684 n (MvPowerSeries (Fin 1) W)) (h0 : I 0 = 1) (hs : ∀ N, I (N + 1) = (I N).map φ * G)
    (a : ∀ i j, v593690 (c * p) (G i j)) (b : ∀ i j, v593690 c (Γ i j)) (N : ℕ) (i j) : v593690 (3 * c * p ^ N) ((Γ.map (φ ^ N :) * I N : w988684 n _) i j) := by
  obtain ⟨D, d, t⟩ : ∃ D, D + 2 * c ≤ 2 * c * p ^ N ∧ ∀ i j, v593690 D (I N i j) := by
    induction N with
    | zero => exact ⟨0, by simp, fun i j => by
        rw [h0, ← Matrix.map_one _ (map_zero MvPowerSeries.C) (map_one MvPowerSeries.C)]; exact w577482 _⟩
    | succ N ih =>
      obtain ⟨D, d, t⟩ := ih
      exact ⟨D * p + c * p, by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right p d, Nat.mul_le_mul_left c h],
        hs N ▸ w288762 (fun i j => by simpa using (t i j).v099498 e 1) a⟩
  exact (w288762 (M := Γ.map (φ ^ N :)) (fun i j => (b i j).v099498 e N) t i j).mono (by nlinarith)
theorem w740874 {A B : Type} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B} {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) :
    (ψ ^ N).comp τ = τ.comp (φ ^ N) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih, RingHom.comp_assoc]
theorem w004309 {M M' : w988684 n W} {k : ℕ} (e : M * M' = (p : W) ^ k • 1) : M.det ^ n ∣ (p : W) ^ (k * n * n) := by
  rw [pow_mul, pow_mul]
  exact pow_dvd_pow_of_dvd ⟨M'.det, by rw [← det_mul, e]; simp⟩ n
theorem w858303 [IsLocalRing W] (hp : p.Prime) (h : ¬ IsUnit (p : W)) {c : ℕ} (hc : c < p) : IsUnit (c.factorial : W) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt hc)).map (Int.castRingHom W)
  refine isUnit_of_mul_isUnit_right (x := b) ?_
  simpa using (IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left fun t => h (by simpa using isUnit_of_mul_isUnit_right t)
end w803312

end w581521.w380013.w256058
