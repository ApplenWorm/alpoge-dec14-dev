import P.M23520

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.Ab
open Matrix w581521.L w581521.w418758 w581521.w245920.M
open w810138 (v460876 v886128 w613553)
open E (w870640)
variable {g : ℕ} {D : w063846} {C : D.v410370} {y : w295602 D.n ℝ} {U V : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w810138.w300491 g} {k k' : w870640}
  {O : ValuationSubring ℂ}

lemma w747341 {M : Type} [AddCommGroup M] [Module ℂ M] (f : w295602 D.n ℂ →ₗ[ℂ] w295602 D.n ℂ →ₗ[ℂ] M)
    (h : ∀ u ∈ U, ∀ v ∈ V, f (v337716 (w729349 u)) (v337716 (w729349 v)) = 0) : ∀ a ∈ v015092 U, ∀ b ∈ v015092 V, f a b = 0 := fun _ p b q =>
  w121806 (W := LinearMap.ker (f.flip b)) (fun u m => w121806 (W := LinearMap.ker (f (v337716 (w729349 u)))) (h u m) q) p
lemma w529678 (u v : w295602 D.n ℚ) : ad D.L ℂ (v337716 (w729349 u)) *ᵥ v337716 (w729349 v) = v337716 (w729349 (ad D.L ℚ u *ᵥ v)) := (w427907 _ _).trans (congrArg v337716 (w412362 u v))
lemma w717016 (h : U ≤ D.w481399 V) : ∀ a ∈ v015092 U, w697109 D.L a (v015092 V) := w747341 (mulVecBilin ℂ ℂ ∘ₗ w447472 D.L ℂ) fun u p v q =>
  (w529678 u v).trans (by rw [w605519, w860166.1 (h p) v q]; exact funext fun i => by simp [v337716, w729349])
lemma w047375 (r : Real D U ρ y τ) : ∀ a ∈ v015092 U, ∀ b ∈ v015092 U, w541791 ρ ℂ (ad D.L ℂ a *ᵥ b) = w541791 ρ ℂ a * w541791 ρ ℂ b - w541791 ρ ℂ b * w541791 ρ ℂ a :=
  fun a p b q => sub_eq_zero.1 (w747341 ((mulVecBilin ℂ ℂ ∘ₗ w447472 D.L ℂ).compr₂ (w541791 ρ ℂ) - ((LinearMap.mul ℂ _).compl₁₂ (w541791 ρ ℂ) (w541791 ρ ℂ) -
    ((LinearMap.mul ℂ _).compl₁₂ (w541791 ρ ℂ) (w541791 ρ ℂ)).flip)) (fun u p v q => sub_eq_zero.2 (by
      change w541791 ρ ℂ (ad D.L ℂ _ *ᵥ _) = w541791 ρ ℂ _ * w541791 ρ ℂ _ - w541791 ρ ℂ _ * w541791 ρ ℂ _
      rw [w529678, w572096, w572096, w572096, w356792, w356792, w356792, (r.2.2.2.1 u p).2 v q]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) a p b q)
lemma w776711 (R : Type) [CommRing R] : w825663 D.L R = (Int.castRingHom R).mapMatrix (w825663 D.L ℤ) := Matrix.ext fun _ _ => rfl
lemma w775305 {u : w295602 D.n ℚ} (h : ∀ x ∈ V, u ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) : ∀ z ∈ v015092 V, v337716 (w729349 u) ⬝ᵥ w825663 D.L ℂ *ᵥ z = 0 := fun _ m =>
  (toBilin'_apply' _ _ _).symm.trans (w121806 (W := LinearMap.ker (toBilin' (w825663 D.L ℂ) (v337716 (w729349 u)))) (fun x p =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [w776711 ℚ, w776711 ℂ, mulVec, dotProduct, v337716, w729349] using congrArg (Rat.cast : ℚ → ℂ) (h x p))) m)
lemma w786746 (x : w295602 D.n ℂ) : ((w825663 D.L ℤ).det : ℂ) • x = (Int.castRingHom ℂ).mapMatrix (w825663 D.L ℤ).adjugate *ᵥ w825663 D.L ℂ *ᵥ x := by
  rw [mulVec_mulVec, w776711 ℂ, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
lemma w083631 (q : ℚ) (h : ∀ (l : ℕ) (_ : Fact l.Prime), ‖(q : ℚ_[l])‖ ≤ 1) : ∃ z : ℤ, q = z :=
  ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l p c => by
    have := Fact.mk p
    exact (PadicInt.norm_int_lt_one_iff_dvd (q.den : ℤ)).not.1 (PadicInt.isUnit_iff.1 (PadicInt.isUnit_den q (h l this))).not_lt
      (Int.natCast_dvd_natCast.2 c))).symm⟩
lemma w269440 {t β : ℕ} {z : ℂ} (h : t ∣ β) (m : t * z ∈ O) : β * z ∈ O := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_mem m (natCast_mem O c)
lemma w378802 {N : ℕ} (h : D.v699124 V N) : w055914 D.L O ((w825663 D.L ℤ).det.natAbs * N : ℕ) (v015092 V) := fun x m o i => by
  have k : ∀ j, N * (w825663 D.L ℂ *ᵥ x) j ∈ O := fun j => by
    obtain ⟨b, w747348, w583709⟩ := h.2 (Pi.single j 1)
    have := w775305 w583709 x m
    rw [show v337716 (w729349 ((N : ℚ) • w684624 (Pi.single j 1) - w684624 b)) = Pi.single j (N : ℂ) - w912599 ℂ b from funext fun i => by
      by_cases e : i = j <;> simp [v337716, w729349, w684624, w912599, e], sub_dotProduct, single_dotProduct, sub_eq_zero, w198395] at this
    exact this ▸ o _ (w023700.1 le_rfl b w747348) fun i => intCast_mem O _
  have e : N * ((w825663 D.L ℤ).det * x i) ∈ O := by
    rw [show (w825663 D.L ℤ).det * x i = _ from congrFun (w786746 x) i, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ => by rw [mul_left_comm]; exact mul_mem (intCast_mem O _) (k j)
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc, mul_left_comm, Nat.cast_natAbs]
  rcases abs_choice (w825663 D.L ℤ).det with c | c <;> rw [c]
  exacts [e, by rw [Int.cast_neg, neg_mul, mul_neg]; exact neg_mem e]
lemma v757872 {t : ℕ} (h : w810138.v699124 (ρ '' U) t) {x} (m : x ∈ v015092 U) (o : ∀ a ∈ v015092 U, w853093 O (w541791 ρ ℂ a) → (w541791 ρ ℂ x * w541791 ρ ℂ a).trace ∈ O)
    (i j : w613553 g) : t * w541791 ρ ℂ x i j ∈ O := by
  obtain ⟨B, ⟨u, p, e⟩, q⟩ := h.2 (single j i 1)
  have z : (((t : ℚ) • v886128 (single j i 1) - v886128 B).map (Rat.castHom ℂ) * w541791 ρ ℂ x).trace = 0 :=
    w121806 (W := LinearMap.ker (traceLinearMap (w613553 g) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ
      (((t : ℚ) • v886128 (single j i 1) - v886128 B).map (Rat.castHom ℂ)) ∘ₗ w541791 ρ ℂ)) (fun v s => by
      change trace (_ * w541791 ρ ℂ _) = 0
      rw [w572096, w356792]
      exact (congrArg trace (Matrix.map_mul (f := Rat.castHom ℂ)).symm).trans ((AddMonoidHom.map_trace (Rat.castHom ℂ) _).symm.trans
        (by rw [q _ ⟨v, s, rfl⟩, map_zero]))) m
  have e' : w541791 ρ ℂ (v337716 (w729349 u)) = B.map (Int.cast : ℤ → ℂ) := by rw [w572096, w356792, e, w234091.w236753.w978149]
  rw [show ((t : ℚ) • v886128 (single j i 1) - v886128 B).map (Rat.castHom ℂ) = single j i (t : ℂ) - B.map (Int.cast : ℤ → ℂ) from
    Matrix.ext fun a b => by by_cases c : j = a ∧ i = b <;> simp [v886128, single_apply, c], sub_mul, trace_sub, trace_single_mul,
    sub_eq_zero, trace_mul_comm, ← e'] at z
  exact (show t * w541791 ρ ℂ x i j = _ from z) ▸ o _ (Submodule.subset_span ⟨u, p, rfl⟩) fun a b => e' ▸ intCast_mem O _
lemma v807956 (l1 : w810138.v804937) (w079641 : w810138.v972529) (w753228 : w234091.w706953) (t1 : w700457) {l : ℕ} [Fact l.Prime] (P : v921748 l) (i : C.w231743 k y) (le : k ≤ k')
    (d : w070497 y U V) (r : Real D U ρ y τ) {m c₀ c t N : ℕ} (m0 : m ≠ 0) (hm : ∀ a, w684624 a ∈ U → ∃ A, v886128 A = (m : ℚ) • ρ (w684624 a))
    (w691979 : ∀ σ ∈ w239167 k', ∃ u v, C.w180751 σ y y u ∧ w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 ∧ v942538 U ρ u v)
    (op : ∀ N, 0 < N → ∃ k' : w870640, FiniteDimensional ℚ k' ∧ ∀ σ ∈ w239167 k', ∃ v, w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 ∧ w810138.w217070 N (v N) 1)
    (lc : ∀ β U (d : Loc D.L (w613553 g) c₀ P.O β U), d.w591806 → w055914 D.L P.O ((c.factorial * β) ^ c) U)
    (w685942 : w475863 D.L c₀ (v015092 (w476996 y)) (v015092 V) (v015092 U) (w833695 C k y P)) {e} (tor : v261831 D.L P.O t (v015092 (w476996 y)) (w833695 C k y P) e) (w807418 : D.v699124 V N)
    (B : ℕ) : ∃ (H : Subgroup (w239167 k')) (k₁ : w870640), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ v468098 H k₁ ∧ ∀ k₂ b (β : ℕ), k' ≤ k₂ → v468098 H k₂ →
      b ≤ B → w467740 U ρ τ k₂ b → t ∣ β → b ∣ β → m ∣ β → (w825663 D.L ℤ).det.natAbs * N ∣ β → w055914 D.L P.O ((c.factorial * β) ^ c) (v015092 U) := by
  classical
  obtain ⟨a, b, h⟩ := hom (l := l) l1 w079641 i le fun σ s => (w691979 σ s).elim fun _ h => h.imp fun _ h => ⟨h.2.1, h.2.2.1⟩
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : w239167 k' →* GL (Fin D.n) ℂ × GL (w613553 g) ℂ, (∀ σ, (Φ σ).1.1 = (a σ).map (w399938 P)) ∧ ∀ σ, (Φ σ).2.1 = (b σ).map (w399938 P) :=
    ⟨((w399938 P).mapMatrix.toMonoidHom.comp a).toHomUnits.prod ((w399938 P).mapMatrix.toMonoidHom.comp b).toHomUnits, fun _ => rfl, fun _ => rfl⟩
  let W := fun (Γ : Subgroup (GL (Fin D.n) ℂ × GL (w613553 g) ℂ)) (z : ℂ) => ∀ x ∈ v015092 U, w853093 P.O (w541791 ρ ℂ x) →
    z • w541791 ρ ℂ x ∈ Submodule.span P.O ((·.2.1) '' (Γ : Set (GL (Fin D.n) ℂ × GL (w613553 g) ℂ)))
  have w965897 : ∀ Γ z (c : P.O), W Γ z → W Γ (z * c) := fun Γ z c w x p q => by
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ c (w x p q)
  obtain ⟨Γ, ⟨g1, g2, π, w731638, w969539⟩, w544947⟩ := (InvImage.wf (fun Γ => (Finset.range (B + 1)).filter fun t : ℕ => W Γ t) wellFounded_lt).has_min
    {Γ | Γ.relIndex Φ.range ≠ 0 ∧ Γ.relIndex Φ.range ≤ g + g + 1 ∧ ∃ π : ℂ, π ≠ 0 ∧ ∀ γ ∈ Φ.range, w853093 P.O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ}
    ⟨⊤, by simp, by simp, 1, one_ne_zero, fun _ _ _ => trivial⟩
  obtain ⟨j, hj⟩ := w928543 P π⁻¹
  obtain ⟨k₁, f, o⟩ := op _ (v424999 (p := l) (j := j))
  refine ⟨Γ.comap Φ, k₁, (Γ.index_comap Φ).symm ▸ g1, (Γ.index_comap Φ).symm ▸ g2, ⟨f, fun σ s => w969539 _ ⟨σ, rfl⟩ fun p q => ?_⟩,
    fun k₂ s β le' w130284 w131807 sp d1 d2 d3 w485701 => lc β _ ⟨_, _, _, e, w541791 ρ ℂ, Φ.range, w685942, ⟨tor.1, fun χ p q => w269440 d1 (tor.2.1 χ p q), tor.2.2⟩,
      ⟨natCast_mem _ _, fun x p q j => w269440 w485701 (w378802 w807418 x p q j)⟩, ⟨w842981 r.2.2.1, fun x p => ⟨w047375 r x p, fun o p' q => w269440 d3 ?_,
        fun o p' q => w269440 d2 (v757872 sp.1 p o p' q)⟩⟩, ?_⟩ fun Γ' _ w674330 w399631 w514551 => ?_⟩
  · obtain ⟨v, v1, v2, v3⟩ := o σ s
    obtain ⟨w, e⟩ := w342903 ((w138995 l1 w079641 (h σ).2 v1 v2 j).trans ((w810138.w645496.w205267.1 v3).trans ((map_one _).trans (map_one (w510753 j)).symm)))
    rw [p2, eq_add_of_sub_eq e, ← RingHom.mapMatrix_apply, map_add, map_one, add_sub_cancel_right]
    convert mul_mem hj (w481829 P (w p q)) using 1
    simp [mul_left_comm, mul_assoc]
  · obtain ⟨B, -, e⟩ := w502884 hm
    rw [show m * w541791 ρ ℂ x p' q = _ from congrFun (congrFun (e x p).symm p') q, w234091.w236753.w845736, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (o i) (intCast_mem _ _)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, v, u1, v1, v2, w412269⟩ := w691979 σ σ.2
    rw [p1, p2]
    exact ⟨fun _ _ => w481829 P _, fun _ _ => w481829 P _, fun x p => ⟨v959090 P w753228 r.1 (h σ).1 p, fun q => w990904 P w753228 t1 d
      (fun z m => σ.2 z (le m)) (h σ).1 q, w458558 P w753228 r.1 m0 hm (h σ).1 u1 (w138995 l1 w079641 (h σ).2 v1 v2) w412269 x p⟩⟩
  have w : W Γ s := w395834 P l1 w079641 sp fun σ m _ _ => ⟨_, (h ⟨σ, fun z p => m z (le' p)⟩).2, Submodule.subset_span ⟨_, w130284.2 _ m, p2 _⟩⟩
  change W Γ' β
  obtain ⟨q, hq⟩ := id d2
  rw [hq, Nat.cast_mul]
  refine w965897 Γ' s ⟨q, natCast_mem _ _⟩ (by_contra fun n => w544947 Γ' ⟨w674330, w399631.trans (by simp), w514551⟩ (lt_of_le_not_ge (fun t p => ?_) fun p =>
    n (Finset.mem_filter.1 (p (Finset.mem_filter.2 ⟨Finset.mem_range_succ_iff.2 w131807, w⟩))).2))
  rw [Finset.mem_filter] at p ⊢
  obtain ⟨z, e | e⟩ := ValuationRing.cond (⟨s, natCast_mem _ _⟩ : P.O) ⟨t, natCast_mem _ _⟩
  exacts [⟨p.1, (show (s : ℂ) * z = t from congrArg Subtype.val e) ▸ w965897 _ _ z w⟩,
    (n ((show (t : ℂ) * z = s from congrArg Subtype.val e) ▸ w965897 _ _ z p.2)).elim]
lemma w672876 {N M : ℕ} (h : D.v699124 U N) (M0 : 0 < M) (u : ∀ l ∈ N.primeFactors, ∃ (_ : Fact l.Prime) (P : v921748 l), w055914 D.L P.O M (v015092 U)) :
    D.v699124 U M := ⟨M0, fun a => by
  obtain ⟨b, w747348, w583709⟩ := h.2 a
  have w314287 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  have m := U.smul_mem (N : ℚ)⁻¹ w747348
  have o : ∀ x ∈ U, (w684624 a - (N : ℚ)⁻¹ • w684624 b) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := fun x p => by
    rw [← inv_smul_smul₀ w314287 (w684624 a), ← smul_sub, smul_dotProduct, w583709 x p, smul_zero]
  choose z hz using fun i => w083631 (((M : ℚ) • (N : ℚ)⁻¹ • w684624 b) i) fun l hl => by
    by_cases c : l ∣ N
    · obtain ⟨_, P, u⟩ := u l (hl.out.mem_primeFactors c h.1.ne')
      have := u _ (Submodule.subset_span ⟨_, m, rfl⟩) (fun x p q => by
        have := w775305 o x p
        rw [show v337716 (w729349 (w684624 a - (N : ℚ)⁻¹ • w684624 b)) = w912599 ℂ a - v337716 (w729349 ((N : ℚ)⁻¹ • w684624 b)) from funext fun i => by simp [v337716, w729349, w684624, w912599],
          sub_dotProduct, sub_eq_zero] at this
        rw [← this]
        simp only [dotProduct, mulVec]
        exact sum_mem fun i _ => mul_mem (intCast_mem _ _) (sum_mem fun j _ => mul_mem (intCast_mem _ _) (q j))) i
      rw [← P.int, map_ratCast]
      simpa [v337716, w729349] using this
    rw [show ((M : ℚ) • (N : ℚ)⁻¹ • w684624 b) i = (M * b i : ℤ) / N by simp [w684624]; ring, Padic.eq_padicNorm, padicNorm.div,
      (padicNorm.nat_eq_one_iff N).2 c, div_one]
    exact_mod_cast padicNorm.of_int (p := l) (M * b i)
  rw [← funext_iff] at hz
  exact ⟨z, (show _ = w684624 z from hz) ▸ U.smul_mem _ m, fun x p => by
    rw [← show _ = w684624 z from hz, ← smul_sub, smul_dotProduct, o x p, smul_zero]⟩⟩
lemma v407895 (A : ℕ) {N : ℕ} (w314287 : 0 < N) : (A + 1) ^ N.primeFactors.card ≤ (A + 1) ^ (A + 1) * N := by
  rw [← Finset.card_filter_add_card_filter_not (fun p => p < A + 1), pow_add]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right A.succ_pos ((Finset.card_le_card fun p h => Finset.mem_range.2
    (Finset.mem_filter.1 h).2).trans_eq (Finset.card_range _))) ((Finset.pow_card_le_prod _ id _ fun p h => not_lt.1
      (Finset.mem_filter.1 h).2).trans (Nat.le_of_dvd w314287 ((Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
        N.prod_primeFactors_dvd)))
def w488775 (Y : ℝ) (x e : ℕ) : Prop := (x : ℝ) ≤ Y ^ e
section
variable {Y : ℝ} {x x' e e' : ℕ} (w916073 : 2 ≤ Y)
lemma w488775.mul (h : w488775 Y x e) (h' : w488775 Y x' e') : w488775 Y (x * x') (e + e') := by
  rw [w488775, Nat.cast_mul, pow_add]; exact mul_le_mul h h' x'.cast_nonneg (x.cast_nonneg.trans h)
lemma w488775.pow (h : w488775 Y x e) (c : ℕ) : w488775 Y (x ^ c) (e * c) := by rw [w488775, Nat.cast_pow, pow_mul]; exact pow_le_pow_left₀ x.cast_nonneg h c
lemma w488775.v376620 (h : w488775 Y x e) (l : x' ≤ x) : w488775 Y x' e := (Nat.cast_le.2 l).trans h
include w916073
lemma w488775.w220534 (x : ℕ) : w488775 Y x x := (show (x : ℝ) ≤ 2 ^ x by exact_mod_cast x.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two w916073 x)
lemma w488775.v224196 (h : w488775 Y x e) : w488775 Y (x + 2) (e + 2) := by
  have := one_le_pow₀ (n := e) (one_le_two.trans w916073)
  rw [w488775] at h ⊢
  rw [pow_add, Nat.cast_add, Nat.cast_two]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two w916073 2) (zero_le_one.trans this)]
lemma w488775.fin (x0 : 0 < x) (h : w488775 (Y * 2 ^ x.primeFactors.card) x e) : w488775 Y x (e * 2 + (4 ^ e + 1) ^ (4 ^ e + 1)) := by
  have k : ((4 : ℝ) ^ e) ^ x.primeFactors.card ≤ Y ^ (4 ^ e + 1) ^ (4 ^ e + 1) * x := le_trans (by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (v407895 (4 ^ e) x0)) (mul_le_mul_of_nonneg_right (w488775.w220534 w916073 _) x.cast_nonneg)
  have := h.pow 2
  rw [w488775, mul_pow, ← pow_mul, mul_comm _ (e * 2), pow_mul 2, mul_comm e, pow_mul 2, mul_comm 2, show (2 : ℝ) ^ 2 = 4 by norm_num,
    Nat.cast_pow, sq] at this
  refine le_of_mul_le_mul_right (this.trans ?_) (Nat.cast_pos.2 x0)
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)
end

theorem w992991 (l1 : w810138.v804937) (w079641 : w810138.v972529) (base : w810138.w006228) (a1 : w810138.w496287) (w271599 : w810138.w645496.w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) (w924829 : F.w311857)
    (w485162 : F.w814132) (t1 : w700457) (S : w911996) : w563841 S := fun pl w592866 re sp lc w753228 w410163 w691979 ge tor fl D U₀ s => by
  classical
  obtain ⟨c₀, w592866⟩ := w592866 D
  obtain ⟨w229224, re⟩ := re D
  obtain ⟨w879939, w410163⟩ := w410163 D
  obtain ⟨w908345, tor⟩ := tor D U₀ s
  obtain ⟨cF, fl⟩ := fl D U₀ s
  choose w929975 w691979 using w691979 D
  choose cS sp using sp
  choose w809109 lc using fun g => lc D.n D.L (w613553 g) c₀ ⟨_, D.mem⟩
  obtain ⟨E, hE⟩ := Finite.exists_le fun p : Σ g : Fin (w229224 + 1), Fin (w929975 g + 1) => ((w809109 p.2).factorial + (w908345 + w908345 + (1 + w929975 p.1 +
    (cF + 2) * w929975 p.1 + (p.2 + p.2 + 1) + 2) * cS p.2 + (w929975 p.1).factorial + ((w825663 D.L ℤ).det.natAbs + w879939))) * w809109 p.2
  refine ⟨E * 2 + (4 ^ E + 1) ^ (4 ^ E + 1), fun y hy k η i h U V d => ?_⟩
  have ex := (w924829 D U y d.2.1.1).1
  have w807418 := Nat.find_spec ex
  have w544947 := fun M => Nat.find_min' ex (m := M)
  generalize Nat.find ex = N at w807418 w544947
  have w468464 : (2 : ℝ) ≤ Module.finrank ℚ k + η + 2 := le_add_of_nonneg_left (add_nonneg (Nat.cast_nonneg _) h.1)
  refine ⟨N, w807418, w488775.fin w468464 w807418.1 ?_⟩
  obtain ⟨g₀, w586492, ρ₀, τ₀, i₀, -, u₀, -⟩ := re y U V d
  obtain ⟨r, r1, r2⟩ := fl y hy k η i h U V g₀ ρ₀ τ₀ d u₀.re
  obtain ⟨g, g1, ρ, τ, i', k', u, le, f, dg, hm, w691979⟩ := w691979 g₀ y k U N ρ₀ τ₀ i₀ r i u₀ r1 w807418
  obtain ⟨N', n1, w570428⟩ := w410163 y k η V i h d.1
  obtain ⟨p, t, _, p1, -, t0, t2, -, w823203⟩ := tor y hy k η i h 0
  obtain ⟨p', t', _, p2, pp, w579078, w740169, -, w673979⟩ := tor y hy k η i h p
  have := Fact.mk p1
  replace w691979 : ∀ σ ∈ w239167 k', ∃ u v, (S.C D).w180751 σ y y u ∧ w810138.w180751 σ τ τ v ∧ w810138.w217070 3 (v 3) 1 ∧ v942538 U ρ u v := fun σ m => by
    obtain ⟨_, u, q, -⟩ := w892288 (p := p) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z q => m z (le q)
    exact ⟨u, (w691979 σ u m q).imp fun _ h => ⟨q, h⟩⟩
  have w628036 : ∀ k₂, k' ≤ k₂ → FiniteDimensional ℚ k₂ → Over k₂ τ := fun k₂ l f => ⟨f, fun σ m =>
    (w691979 σ fun z q => m z (l q)).elim fun _ h => h.imp fun _ h => h.2.1⟩
  obtain ⟨-, s1, s2, w624511⟩ := w592866 y i.1
  have lm : V ⊔ U ≤ D.v804134 y := d.2.2.1.trans_le (le_sup_right.trans s1.ge)
  have key : ∀ l : N.primeFactors, ∃ (H : Subgroup (w239167 k')) (k₁ : w870640), H.index ≠ 0 ∧ H.index ≤ g + g + 1 ∧ v468098 H k₁ ∧
      ∃ (_ : Fact l.1.Prime) (P : v921748 l), ∀ k₂ b, k' ≤ k₂ → v468098 H k₂ → b ≤ (Module.finrank ℚ k' * (g + g + 1) ^ N.primeFactors.card + 2) ^ cS g →
        w467740 U ρ τ k₂ b → w055914 D.L P.O (((w809109 g).factorial * (t * t' * b * (w929975 g₀).factorial * ((w825663 D.L ℤ).det.natAbs * N') : ℕ)) ^ w809109 g)
          (v015092 U) := fun l => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors l.2)
    obtain ⟨P⟩ := (pl l).1
    obtain ⟨w747348, -, w583709, -⟩ := ge D y k l P i U V d
    obtain ⟨t₁, e, d1, tr⟩ : ∃ t₁ : ℕ, ∃ e, t₁ ∣ t * t' ∧ v261831 D.L P.O t₁ (v015092 (w476996 y)) (w833695 (S.C D) k y P) e := by
      by_cases c : l.1 = p
      exacts [(w673979 l P (c.trans_ne pp.symm)).elim fun e h => ⟨t', e, dvd_mul_left _ _, h.1⟩,
        (w823203 l P c).elim fun e h => ⟨t, e, dvd_mul_right _ _, h.1⟩]
    obtain ⟨H, k₁, h1, h2, h3, h4⟩ := v807956 l1 w079641 w753228 t1 P i le d u.re (Nat.factorial_ne_zero _) hm w691979
      (fun N => w241230 l1 w079641 base a1 w271599 c2 f1 (w628036 _ le_rfl f)) (lc g P.O) ⟨⟨(w624511 V U d).1, (w624511 V U d).2.1, w747348,
        inf_le_left.trans (by rw [← d.2.2.1, w908449])⟩, ⟨fun a m b q => w717016 inf_le_right a m b (by
          rwa [s1, ← d.2.2.1, w908449, w908449, ← sup_assoc]), w717016 d.2.2.2.1⟩, s2, w583709⟩ tr n1 _
    exact ⟨H, k₁, h1, h2, h3, this, P, fun k₂ b w087246 w105579 w358612 w862949 => h4 k₂ b _ w087246 w105579 w358612 w862949 (((d1.mul_right _).mul_right _).mul_right _)
      (((dvd_mul_left _ _).mul_right _).mul_right _) ((dvd_mul_left _ _).mul_right _) (dvd_mul_left _ _)⟩
  choose H k₁ h1 h2 h3 h4 using key
  have := fun l => (h3 l).1
  obtain ⟨k₂, le', w130284, w102650⟩ := w989811 f1 (k₁ := ⨆ l, k₁ l) (Subgroup.index_iInf_ne_zero h1) ⟨inferInstance, fun σ m =>
    Subgroup.mem_iInf.2 fun l => (h3 l).2 σ fun z q => m z (le_iSup k₁ l q)⟩
  replace w102650 := w102650.trans (Nat.mul_le_mul_left _ ((Subgroup.index_iInf_le H).trans (Finset.prod_le_pow_card _ _ _ fun l _ => h2 l)))
  rw [Finset.card_univ, Fintype.card_coe] at w102650
  obtain ⟨b, w747348, w583709⟩ := sp g k₂ τ _ (w628036 _ le' w130284.1) (w824467 l1 u.re) (w614586 w924829 u ((w485162 D U y).2 d.2.1).2.1 (le_sup_right.trans lm))
  replace w747348 := w747348.trans (Nat.pow_le_pow_left (Nat.add_le_add_right w102650 2) _)
  have w277002 := w583709.1.1
  have d0 := (Int.natAbs_pos (a := (w825663 D.L ℤ).det)).2 fun z => w084195 (R := ℚ) D.mem (by rw [w776711 ℚ, ← RingHom.map_det, z, map_zero])
  have n0 := n1.1
  have o : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ one_le_two
  have w037897 := le_mul_of_one_le_right (zero_le_two.trans w468464) o
  have w916073 := w468464.trans w037897
  have w202979 : w488775 _ (2 ^ N.primeFactors.card) 1 := (Nat.cast_pow _ _).trans_le ((le_mul_of_one_le_left (by positivity)
    (one_le_two.trans w468464)).trans_eq (pow_one _).symm)
  have bp : ∀ a, w488775 _ (a ^ N.primeFactors.card) a := fun a => (one_mul a ▸ w202979.pow a :).v376620 (by
    rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left a.lt_two_pow_self.le _)
  have up : ∀ {x e : ℕ}, (x : ℝ) ≤ _ ^ e → w488775 _ x e := fun h => h.trans (pow_le_pow_left₀ (zero_le_two.trans w468464) w037897 _)
  refine le_trans (w488775.v376620 (((w488775.w220534 w916073 _).mul (((((up (x := p * t) ((Nat.cast_mul p t).trans_le t2)).v376620 (Nat.le_mul_of_pos_left _ p1.pos)).mul
    ((up (x := p' * t') ((Nat.cast_mul p' t').trans_le w740169)).v376620 (Nat.le_mul_of_pos_left _ p2.pos))).mul (((((((up (e := 1) (by
      linarith [h.1, pow_one (Module.finrank ℚ k + η + 2)])).mul (bp _)).mul (((up r2).v224196 w916073).pow _)).v376620 dg).mul (bp _)).v224196 w916073).pow _ |>.v376620 w747348)).mul
        (w488775.w220534 w916073 _) |>.mul ((w488775.w220534 w916073 _).mul (up w570428)))).pow _) (w544947 _ (w672876 w807418 (by positivity) fun l m => ?_)))
    (pow_le_pow_right₀ (one_le_two.trans w916073) (hE ⟨⟨g₀, Nat.lt_succ_of_le w586492⟩, g, Nat.lt_succ_of_le g1⟩))
  obtain ⟨_, P, q⟩ := h4 ⟨l, m⟩
  exact ⟨_, P, by
    rw [Nat.cast_pow, Nat.cast_mul]
    exact q k₂ b le' ⟨w130284.1, fun σ s => Subgroup.mem_iInf.1 (w130284.2 σ s) _⟩ w747348 w583709⟩

end w581521.w260135.Ab
