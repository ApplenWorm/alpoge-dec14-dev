import P.M03304
import P.M38827

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.w172655
open Matrix w581521.N w581521.N.w334136 w810138.w250134
open Finsupp (degree single)

theorem w718344 {A : Type} [CommRing A] {Φ : ℕ → A → Prop} {n e : ℕ} (one : Φ 0 1)
    (mul : ∀ {e e' f g}, Φ e f → Φ e' g → Φ (e + e' + 1) (f * g)) (neg : ∀ {e f}, Φ e f → Φ e (-f))
    (sum : ∀ {e} {f : Equiv.Perm (Fin n) → A}, (∀ σ, Φ e (f σ)) → Φ (e + 1) (∑ σ, f σ)) {M : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j, Φ e (M i j)) : Φ ((e + 1) * n + 1) M.det := by
  have : ∀ (f : Fin n → Fin n) (s : Finset (Fin n)), Φ ((e + 1) * s.card) (∏ i ∈ s, M (f i) i) := fun f s => by
    induction s using Finset.induction_on with
    | empty => exact one
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (M _ _)]; exact mul ih (h _ _)
  rw [det_apply]
  refine sum fun σ => ?_
  have := this σ Finset.univ
  rw [Finset.card_fin] at this
  rcases Int.units_eq_one_or σ.sign with c | c <;> rw [c]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact neg this
variable {k : IntermediateField ℚ ℂ} {D E e e' m n : ℕ}
theorem v279669 (h : n.factorial ≤ D) : (Finset.univ : Finset (Equiv.Perm (Fin n))).card ≤ D := by
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
theorem w009344 (hD : n.factorial ≤ D) {M : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, w224615 k (D ^ e) (M i j)) :
    w224615 k (D ^ ((e + 1) * n + 1)) M.det :=
  w718344 (Φ := fun e => w224615 k (D ^ e)) (w043612 one_pos) (fun h h' => w224615.le (pow_add D _ _ ▸ h.mul h')
    (n.factorial_pos.trans_le hD) (Nat.le_succ _)) w224615.v480196 (fun h => w769672 (fun σ _ => h σ) (v279669 hD)) h
theorem w733212 {S : Set ℂ} (hS : S.Finite) (h : ∀ a ∈ S, w123946 a) : ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k) (D : ℕ),
    0 < D ∧ ∀ a ∈ S, w224615 k D a := by
  haveI := hS.to_subtype
  haveI fd := IntermediateField.finiteDimensional_adjoin fun a ha => (h a ha).isIntegral
  obtain ⟨D, h0, h1⟩ := w115031 hS.toFinset fun a ha => IntermediateField.subset_adjoin ℚ S (hS.mem_toFinset.1 ha)
  exact ⟨_, fd, D, h0, fun a ha => h1 a (hS.mem_toFinset.2 ha)⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : w580425 A N} {f g : A}
theorem w884831 (R : w580425 A N) (w : List (Fin N)) : IsLinearMap ℂ (R.w324956 w) := by
  induction w with
  | nil => exact R.ev.toLinearMap.isLinear
  | cons a w ih => exact ((ih.mk' _).comp (R.d a).toLinearMap).isLinear
theorem w682978 {J : Type} (w : List (Fin N)) (s : Finset J) (f : J → A) : R.w324956 w (∑ j ∈ s, f j) = ∑ j ∈ s, R.w324956 w (f j) :=
  map_sum ((w884831 R w).mk' _) f s
theorem w360058 (w : List (Fin N)) : ∀ {f g : A}, (∀ u v, u.length + v.length = w.length → w224615 k E (R.w324956 u f * R.w324956 v g)) →
    w224615 k (E * 2 ^ w.length) (R.w324956 w (f * g)) := by
  induction w with
  | nil => exact fun h => by simpa [w580425.w324956] using h [] [] rfl
  | cons a w ih =>
    intro f g h
    rw [w580425.w324956, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, (w884831 R w).map_add, List.length_cons, pow_succ, ← mul_assoc]
    exact (ih fun u v c => h u (a :: v) (congrArg (· + 1) c)).add
      (ih fun u v c => h (a :: u) v ((Nat.succ_add _ _).trans (congrArg (· + 1) c))) le_rfl
theorem w126605 (h : R.Flat m f) (g : A) : R.Flat m (f * g) := fun w hw => by
  have := (w360058 (R := R) (k := ⊤) (E := 0) (g := g) w fun u v c => by rw [h u (by omega), zero_mul]; exact w592270).2.2 (.refl ℂ)
  simpa using this
def w654877 (k : IntermediateField ℚ ℂ) (R : w580425 A N) (δ m D : ℕ) (f : A) : Prop :=
  ∀ w, w.length ≤ m → w224615 k (D * δ ^ (2 * w.length - 1)) (R.w324956 w f)
variable {δ : ℕ}
theorem w654877.le (h : w654877 k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (he : e ≤ e') : w654877 k R δ m (D ^ e') f :=
  fun w hw => (h w hw).up (mul_dvd_mul_right (pow_dvd_pow D he) _) (by positivity)
theorem w654877.mul (h : w654877 k R δ m (D ^ e) f) (h' : w654877 k R δ m (D ^ e') g) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) :
    w654877 k R δ m (D ^ (e + e' + 1)) (f * g) := fun w hw =>
  (w360058 (E := D ^ (e + e') * δ ^ (2 * w.length - 1)) w fun u v c => ((h u (by omega)).mul (h' v (by omega))).up (by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow δ (by omega))) (by positivity)).up (by
    rw [pow_succ, mul_right_comm _ D]
    exact mul_dvd_mul_left _ ((pow_dvd_pow 2 hw).trans h2)) (by positivity)
theorem w654877.v480196 (h : w654877 k R δ m D f) : w654877 k R δ m D (-f) := fun w hw => (w884831 R w).map_neg f ▸ (h w hw).v480196
theorem w654877.add (h : w654877 k R δ m D f) (h' : w654877 k R δ m D g) (h2 : 2 ≤ E) : w654877 k R δ m (D * E) (f + g) := fun w hw => by
  rw [(w884831 R w).map_add, mul_right_comm]
  exact (h w hw).add (h' w hw) h2
theorem w377246 {J : Type} {s : Finset J} {f : J → A} (h : ∀ j ∈ s, w654877 k R δ m D (f j)) (hs : s.card ≤ E) :
    w654877 k R δ m (D * E) (∑ j ∈ s, f j) := fun w hw => by
  rw [w682978, mul_right_comm]
  exact w769672 (fun j hj => h j hj w hw) hs
theorem w654877.smul {c : ℂ} (h : w654877 k R δ m D f) (hc : w224615 k E c) : w654877 k R δ m (E * D) (c • f) := fun w hw => by
  rw [(w884831 R w).map_smul, mul_assoc]
  exact hc.mul (h w hw)
theorem w700266 {c : ℂ} (hc : w224615 k D c) : w654877 k R δ m D (algebraMap ℂ A c) := fun
  | [], _ => by simpa [w580425.w324956] using hc
  | a :: w, _ => by rw [w580425.w324956, Derivation.map_algebraMap, (w884831 R w).map_zero]; exact w592270
theorem w667225 : w654877 k R δ m (D ^ 0) 1 := by simpa using w700266 (R := R) (w043612 (k := k) one_pos)
theorem w654877.pow (h : w654877 k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (j : ℕ) :
    w654877 k R δ m (D ^ ((e + 1) * j)) (f ^ j) := by
  induction j with
  | zero => exact pow_zero f ▸ w667225
  | succ j ih => exact pow_succ f j ▸ ih.mul h h0 h1 h2
theorem w719129 : w654877 k R 1 m D f ↔ ∀ w, w.length ≤ m → w224615 k D (R.w324956 w f) := by simp only [w654877, one_pow, mul_one]
theorem w514111 [FiniteDimensional ℚ k] {ι : Type} {G : ι → A} (h : f ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) :
    ∃ D₀ e, 0 < D₀ ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ → (∀ t, w654877 k R δ m D (G t)) → w654877 k R δ m (D ^ e) f := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ | ⟨c, hc, rfl⟩ := hx
    · exact ⟨1, 1, one_pos, fun D _ _ _ _ _ _ h => (pow_one D).symm ▸ h t⟩
    · obtain ⟨D₀, h0, h1⟩ := w115031 {c} fun a ha => Finset.mem_singleton.1 ha ▸ hc
      exact ⟨D₀, 1, h0, fun D _ _ h _ _ _ _ => w700266 ((h1 c (Finset.mem_singleton_self c)).up (h.trans (by simp)) (by positivity))⟩
  | zero => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ w _ => (w884831 R w).map_zero ▸ w592270⟩
  | one => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ => w667225⟩
  | neg x _ ih => exact ih.imp fun _ ih => ih.imp fun _ ih => ⟨ih.1, fun D δ m a b c d h => (ih.2 D δ m a b c d h).v480196⟩
  | add x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => ((h1 D δ m (dvd_of_mul_right_dvd a) b c d h).le (by omega) d
      le_self_add).add ((h3 D δ m (dvd_of_mul_left_dvd a) b c d h).le (by omega) d le_add_self) c⟩
  | mul x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => (h1 D δ m (dvd_of_mul_right_dvd a) b c d h).mul
      (h3 D δ m (dvd_of_mul_left_dvd a) b c d h) (by omega) d b⟩
theorem w407519 {ι : Type} {G : ι → A} {S : Subring A} {P : MvPolynomial ι ℂ} (h : ∀ c ∈ P.coeffs, algebraMap ℂ A c ∈ S)
    (h' : ∀ t, G t ∈ S) : MvPolynomial.aeval G P ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun ν hν => mul_mem (h _ (MvPolynomial.coeff_mem_coeffs ν (MvPolynomial.mem_support_iff.1 hν)))
    (prod_mem fun t _ => pow_mem (h' t) _)
theorem v333374 (Λ : Fin N → ℂ) (w : List (Fin N)) : ∃ ν, degree ν = w.length ∧ (w.map Λ).prod = v454453 Λ ν := by
  induction w with
  | nil => exact ⟨0, rfl, rfl⟩
  | cons a w ih => exact ih.elim fun ν h => ⟨ν + single a 1, by rw [w717339, h.1]; rfl, by
      rw [w585104, ← h.2, List.map_cons, List.prod_cons, mul_comm]⟩
theorem v505032 {J : Type} [Fintype J] {c x : J → ℂ} (hc : ∀ j, w224615 k (D ^ e) (c j)) (hx : ∀ j, w224615 k (E * D ^ e') (x j))
    (w513829 : Fintype.card J ≤ D) : w224615 k (E * D ^ (e + e' + 1)) (∑ j, c j * x j) := by
  rw [pow_succ, pow_add, ← mul_assoc, mul_left_comm]
  exact w769672 (fun j _ => (hc j).mul (hx j)) w513829
theorem w411714 {B : w427199 n ℂ} (h : B.det ≠ 0) {x y : Fin n → ℂ} (e : B *ᵥ x = y) (r : Fin n) : ∑ s, B⁻¹ r s * y s = x r := by
  show (B⁻¹ *ᵥ y) r = _
  rw [← e, mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec]

theorem w626218 : w895011 := by
  intro A _ _ N R ι _ n G b b' P Q l Λ h1 h2 h3 h4 h5 w911673 h7 w376869
  have co : ∀ {P : MvPolynomial ι ℂ}, (∀ ν, w123946 (P.coeff ν)) → ∀ c ∈ P.coeffs, w123946 c := fun h c hc =>
    (MvPolynomial.mem_coeffs_iff.1 hc).elim fun ν e => e.2 ▸ h ν
  obtain ⟨J, w513829⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  have w585370 : ∀ t r, w123946 (J t r) := fun t r => w513829 t r ▸ mem_algebraicClosure_iff.1 (w407519
    (S := (algebraicClosure ℚ ℂ).toSubring.comap R.ev.toRingHom) (fun c hc => mem_algebraicClosure_iff.2
      ((congrArg w123946 (R.ev.commutes c)).mpr (co (fun ν => (h1 ν).2 t r) c hc))) fun t => mem_algebraicClosure_iff.2 (h4 t))
  obtain ⟨k, fd, D₀, s0, s1⟩ := w733212 (S := (P.coeffs ∪ ⋃ t, ⋃ r, insert (J t r) (Q t r).coeffs) ∪ (insert l (Set.range Λ) ∪
    ((⋃ a, Set.range fun r => R.w324956 [a] (G (b r))) ∪ Set.range fun t => R.ev (G t)))) (Set.toFinite _) (by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range]
      exact ⟨⟨co fun ν => (h1 ν).1, w585370, fun t r => co fun ν => (h1 ν).2 t r⟩, ⟨h2, fun a => (h3 a).1⟩, fun a => (h3 a).2, h4⟩)
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range] at s1
  obtain ⟨⟨s1, s2, w624511⟩, ⟨w886459, w407511⟩, w215507, w550863⟩ := s1
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧
      F o ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    have c1 : ∀ c ∈ k, algebraMap ℂ A c ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun c h =>
      Subring.subset_closure (.inr ⟨c, h, rfl⟩)
    have c2 : ∀ t, G t ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun t => Subring.subset_closure (.inl ⟨t, rfl⟩)
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], sub_mem (one_mem _) (w407519 (fun c h => c1 c (s1 c h).1) c2)⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((w513829 _ _).trans (R.ev.commutes _).symm)),
          sub_mem (w407519 (fun c h => c1 c (w624511 _ _ c h).1) c2) (c1 _ (s2 _ _).1)⟩, fun a t => ?_⟩
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← w911673, Algebra.smul_def]
    ring
  choose d e d0 d1 using fun o => w514111 (R := R) (f1 o).2
  obtain ⟨e', he⟩ := Finite.exists_le e
  have d2 := Finset.prod_pos fun o (_ : o ∈ Finset.univ) => d0 o
  have d3 := fun o => Finset.dvd_prod_of_mem d (Finset.mem_univ o)
  generalize ∏ o, d o = D₁ at d2 d3
  obtain ⟨c, hc⟩ : w497977 fun M => (D₀ * D₁ * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * Module.finrank ℚ k + 1) *
    (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e' + 9) * (2 * M) + 1) := by pb
  refine ⟨k, c, fd, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ w279451 N M, ∀ r s, w224615 k (D ^ (M + 2))
      (((l * v454453 Λ ν) • (1 : w427199 n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine w224615.add (D := D ^ (M + 1)) ?_ ((s2 _ _).v480196.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((w561143 (fun a => (w407511 a).up a1 (by omega)) ν).le (by omega) (w299174.1 hν)).mul (w886459.up a1 (by omega))
    · rw [smul_zero]
      exact w592270
  have w570428 : ∀ D, D₀ * D₁ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ D₁ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have w560602 := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans w560602, (Nat.factorial_le le_self_add).trans w560602⟩
  have w074350 := w570428 _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, w694113, w033666⟩ := w225001 (w279451 N M) (by positivity) (fun ν hν => w009344 w074350.2.2.2.2
    (n1 _ w074350.1 (le_add_self.trans w074350.2.2.2.1) ν hν)) w789014
  obtain ⟨g1, g2, w731638, w969539, w120277⟩ := w570428 D e1 e2
  have w809400 : ∀ ν ∈ w279451 N M, ∀ r s, w224615 k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * v454453 Λ ν) • (1 : w427199 n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (w009344 w120277 fun i j => ?_).mul (w033666 ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [w043612 (by positivity), w592270, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, w654877 k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (w550863 t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have w393090 := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans w731638
    have w223984 : ∀ t, w224615 k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.w324956 (a :: w) (G t) - ∑ r, J t r * R.w324956 (a :: w) (G (b r))) := fun t => by
      rw [w580425.w324956, f2, (w884831 R w).map_add, w682978, w682978]
      simp only [(w884831 R w).map_smul, smul_eq_mul, w580425.w324956]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine w769672 (fun o _ => (w360058 (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ w393090) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [w580425.w324956, (f1 _).1, zero_mul]; exact w592270
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((d1 _ D δ _ ((d3 _).trans g2) w393090 (by omega) δ0 ih).le e2 δ0 (he _) (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, w224615 k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.w324956 (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (w215507 a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := v333374 Λ (a :: a' :: w)
        have v3 := w376869 (a :: a' :: w) (by simp)
        simp only [w513829, v2] at v3
        refine (congrArg _ (w411714 v3 (x := fun r => R.w324956 (a :: a' :: w) (G (b r))) ?_ r)).mp
          (v505032 (w809400 ν (w299174.2 (v1.trans_le hm)) r) (fun s => w223984 (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.w324956 (a :: w) (G t)) (∑ r, J t r * R.w324956 (a :: w) (G (b r)))]
    refine (((w223984 t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (v505032 (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans w969539)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine w519644 (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (w694113.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _

theorem w493655 {ψ : A →ₐ[ℂ] A} {T : w427199 N ℂ} (h : R.Sub ψ T) (hT : ∀ a b, w224615 k (D ^ 1) (T a b)) (hD : N ≤ D) (w : List (Fin N)) :
    ∀ f, (∀ u, u.length = w.length → w224615 k E (R.w324956 u f)) → w224615 k (E * D ^ (2 * w.length)) (R.w324956 w (ψ f)) := by
  induction w with
  | nil => exact fun f hf => by simpa [w580425.w324956, (h f).1] using hf [] rfl
  | cons a w ih =>
    intro f hf
    simp only [w580425.w324956, (h f).2, w682978, (w884831 R w).map_smul, smul_eq_mul]
    exact (show 1 + 2 * w.length + 1 = 2 * (a :: w).length by simp; omega) ▸ v505032 (fun b => hT b a)
      (fun b => ih _ fun u c => hf (b :: u) (congrArg (· + 1) c)) ((Fintype.card_fin N).trans_le hD)
theorem w934180 {φ : Fin (N + 1) → A} (h : ∀ i, w654877 k R 1 (m + 1) (D ^ e) (φ i)) (h1 : (N + 1).factorial ≤ D) (h2 : 2 ^ m ∣ D) :
    w654877 k R 1 m (D ^ ((e + 1) * (N + 1) + 1)) (R.w874362 φ).det :=
  w718344 (Φ := fun e => w654877 k R 1 m (D ^ e)) w667225 (fun h h' => h.mul h' ((Nat.factorial_pos _).trans_le h1) one_pos h2) w654877.v480196
    (fun h => w377246 (fun σ _ => h σ) (v279669 h1)) fun i => Fin.cases (fun w hw => h i w (hw.trans m.le_succ)) fun p =>
      w719129.2 fun w hw => w719129.1 (h i) (p :: w) (Nat.succ_le_succ hw)
theorem w945480 : w159975 := fun k N j => by
  obtain ⟨c, hc⟩ : w497977 fun X => (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := by pb
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, w485701⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.w515110 φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, w224615 k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := w689697 h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have w247127 : ∀ i, w654877 k R 1 (M + 1) (D ^ 1) (φ i) := fun i => w719129.2 fun w hw => w485701 _ (.inl ⟨i, w, hw, rfl⟩)
  have w187560 : ∀ g a b, w224615 k (D ^ 1) (T g a b) := fun g a b => w485701 _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have w850106 : ∀ g i, w654877 k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (w719129.2 fun w hw => w224615.le (pow_add D _ _ ▸ w493655 (h1 g) (w187560 g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => w719129.1 (w247127 i) u (c.trans_le hw)) d0 (by omega)).smul ((w009344 ((Nat.factorial_le N.le_succ).trans d1) (w187560 g)).pow j)
  refine w519644 (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (w719129.1 (w247127 i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine w719129.1 (((w934180 (fun i => ?_) d1 d2).mul ((w934180 (fun i => w247127 _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (w485701 z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [w850106 _ _, (w247127 _).le d0 one_pos (by omega)]

end w581521.w624951.w172655
