module
public import P.M68106
public import P.M42473
public import P.M75973
public import P.M37235

@[expose] public section

noncomputable section
namespace w387988.w430892.w687076
open Polynomial w316152 w752520

theorem w140813 : w284851 1 := fun _ _ => ⟨1, 0, 1, one_ne_zero, by simp⟩

theorem w653507 {P Q : ℤ[X]} (hP : w284851 P) (hQ : w284851 Q) :
    w284851 (P * Q) := by
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  obtain ⟨a', b', R', hR', h'⟩ := hQ j hj
  refine ⟨a * a', a * P * b' + b * (a' * Q) + b * b' * (X ^ j - 1), R * R', mul_ne_zero hR hR', ?_⟩
  rw [C_mul, ← h, ← h']
  ring

theorem w868320 {P Q : ℤ[X]} (hP : w284851 P) (hQ : Q ∣ P) : w284851 Q := by
  obtain ⟨Q', rfl⟩ := hQ
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  exact ⟨a * Q', b, R, hR, by rw [← h]; ring⟩

theorem w455089 {P : ℤ[X]} (hP : w284851 P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, R, hR, h⟩ := hP 1 one_ne_zero
  have := congrArg (eval 1) h
  simp at this
  exact hR this.symm

theorem w600215 (l : List ℤ[X]) (h : ∀ P ∈ l, w284851 P) : w284851 l.prod := by
  induction l with
  | nil => exact w140813
  | cons P l ih =>
    rw [List.prod_cons]
    exact w653507 (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

theorem w210973 {W : Type} [AddCommGroup W] (w157548 : v140306 (⊤ : AddSubgroup W)) {R : ℤ} (hR : R ≠ 0)
    (w : W) : ∃ w', R • w' = w := by
  obtain ⟨w', -, hw'⟩ := w157548 R.natAbs (Int.natAbs_ne_zero.2 hR) w (AddSubgroup.mem_top w)
  rcases Int.natAbs_eq R with e | e
  · exact ⟨w', by rw [e, natCast_zsmul]; exact hw'⟩
  · exact ⟨-w', by rw [e, smul_neg, neg_zsmul, neg_neg, natCast_zsmul]; exact hw'⟩

def v721114 (g : ℕ) (P : ℤ[X]) : Prop :=
  w284851 P ∧ P.natDegree ≤ 16 * g ^ 3 ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + 16 * g ^ 3 * (16 * g ^ 3))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : w725540 law V)

omit [IsAlgClosed κ] in
theorem w426432 (π : Module.End ℤ V) {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (φ : W →+ V)
    (hφ : ∀ w, φ (s w) = π (φ w)) (w157548 : v140306 (⊤ : AddSubgroup W)) {F₀ : ℤ[X]}
    (hF₀ : Irreducible (F₀.map (Int.castRingHom ℚ))) (w225853 : ∀ w, aeval π F₀ (φ w) = 0) {J : ℕ} {ψ : ℤ[X]}
    (hψ : dim c (⇑(aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ)) :
    F₀.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ) := by
  by_contra hnd
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hF₀).2 hnd
  obtain ⟨a, w488808, hka, ha⟩ := w153739 a'
  obtain ⟨b, w091031, w777486, hb⟩ := w153739 b'
  rw [algebraMap_int_eq] at ha hb
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) := map_injective _ (Int.castRingHom ℚ).injective_int
  have hrel : F₀ * (C w091031 * a) + expand ℤ J ψ * (C w488808 * b) = C (w488808 * w091031) := by
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
    linear_combination (C (Int.castRingHom ℚ w488808) * C (Int.castRingHom ℚ w091031)) * hab
  have hsub : Set.range φ ⊆ ⇑(aeval (π ^ J) ψ) '' Set.range φ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := w210973 w157548 (mul_ne_zero hka w777486) w
    refine ⟨φ (aeval s (C w488808 * b) w'), ⟨_, rfl⟩, ?_⟩
    have e1 := congrArg (fun P => aeval π P (φ w')) hrel
    simp only [map_add, LinearMap.add_apply] at e1
    rw [map_mul (aeval π) F₀, map_mul (aeval π) (expand ℤ J ψ), Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply] at e1
    rw [w974021 s π φ hφ (C w091031 * a) w', w225853, zero_add, w974021 s π φ hφ (C w488808 * b) w',
      expand_aeval] at e1
    rw [e1, map_zsmul]
  have hsup : ⇑(aeval (π ^ J) ψ) '' Set.range φ ⊆ Set.range φ := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨aeval s (expand ℤ J ψ) w, by rw [← w974021 s π φ hφ, expand_aeval]⟩
  rw [Set.Subset.antisymm hsup hsub] at hψ
  exact lt_irrefl _ hψ

omit [IsAlgClosed κ] in
theorem w580123 (w795580 : w603568) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (w157548 : v140306 (⊤ : AddSubgroup W))
    (w537724 : ∀ w : W, IsOfFinAddOrder w) (F₀ Q : ℤ[X]) (w225853 : ∀ w, aeval π F₀ (aeval π Q (φ w)) = 0)
    (w713276 : ∃ w, aeval π Q (φ w) ≠ 0) : dim c (⇑(aeval π F₀) '' Set.range φ) < dim c (Set.range φ) := by
  obtain ⟨CA, -, hCA⟩ := w018496 c w795580 φ
  obtain ⟨M, w646646, hM⟩ := w917308 c π hπ
  obtain ⟨CK, w471241, hCK⟩ := hM F₀.natDegree
  set e := ∑ i ∈ F₀.support, (F₀.coeff i).natAbs
  have he : ∀ i, |F₀.coeff i| < 2 ^ e := by
    intro i
    have h1 : (F₀.coeff i).natAbs ≤ e := by
      by_cases hi : i ∈ F₀.support
      · exact Finset.single_le_sum (f := fun i => (F₀.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
      · rw [notMem_support_iff.1 hi]
        simp
    have h2 : (F₀.coeff i).natAbs < 2 ^ e := h1.trans_lt Nat.lt_two_pow_self
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hD : 0 < CK * M ^ e := Nat.mul_pos w471241 (pow_pos w646646 _)
  obtain ⟨l, b, w₀, hl, -, -, w472461⟩ := w003761 ((aeval π Q).toAddMonoidHom.comp φ) w537724 w713276
  set k := CA * (CK * M ^ e) ^ dim c (Set.range φ)
  obtain ⟨w, -, hw⟩ := w157548 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  refine hCA (CK * M ^ e) (aeval π F₀).toAddMonoidHom hD (hCK e F₀ le_rfl he) (aeval π Q (φ w))
    ⟨aeval s Q w, (w974021 s π φ hφ Q w).symm⟩ (w225853 w) ?_
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl.two_le k)).trans (w472461 k w hw)
theorem w188078 (w795580 : w603568) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (w451795 : w874027 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (w157548 : v140306 (⊤ : AddSubgroup W))
    (w537724 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {w355463 : ℕ}
    (w734784 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ w355463 * m ^ g) (h : ℤ[X])
    (w713276 : ∃ w, aeval π h (f w) ≠ 0) : ∃ P : ℤ[X], v721114 g P ∧
      dim c (Set.range fun w => aeval π (P * h) (f w)) < dim c (Set.range fun w => aeval π h (f w)) := by
  classical
  set g₁ : W →+ V := (aeval π h).toAddMonoidHom.comp f with hg₁
  have w175291 : ∀ w, g₁ (s w) = π (g₁ w) := fun w => by
    change aeval π h (f (s w)) = π (aeval π h (f w))
    rw [hf]
    exact w974021 π π π.toAddMonoidHom (fun _ => rfl) h (f w)
  obtain ⟨w₁, hw₁⟩ := w713276
  have hex : ∃ k, ∃ F : ℤ[X], w284851 F ∧ F.natDegree = k ∧ ∀ w, aeval π F (g₁ w) = 0 := by
    obtain ⟨F, hF, w168374⟩ :=
      w482435 (w286189 w795580) κ r n law V c q π hq hπ W s g₁ w175291 w157548 w537724 hfin
    exact ⟨_, F, hF, rfl, w168374⟩
  obtain ⟨w387038, w115941, w067641, w830132⟩ := Nat.find_spec hex
  have w159613 : ∀ G : ℤ[X], w284851 G → (∀ w, aeval π G (g₁ w) = 0) → w387038.natDegree ≤ G.natDegree :=
    fun G hG w089497 => by rw [w067641]; exact Nat.find_min' hex ⟨G, hG, rfl, w089497⟩
  have w360743 : w387038 ≠ 0 := w455089 w115941
  have w842001 : w387038.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h0
    have ha0 : a ≠ 0 := by rintro rfl; exact w360743 (by rw [← ha, C_0])
    obtain ⟨w', rfl⟩ := w210973 w157548 ha0 w₁
    apply hw₁
    have h1 := w830132 w'
    rw [← ha, aeval_C, Module.algebraMap_end_apply] at h1
    rw [map_zsmul, map_zsmul]
    exact h1
  have w248952 : ¬ IsUnit w387038.primPart := fun hu =>
    w842001 (by rw [← natDegree_primPart]; exact natDegree_eq_zero_of_isUnit hu)
  obtain ⟨F₀, w061335, Q', hQ'⟩ := WfDvdMonoid.exists_irreducible_factor w248952 (isPrimitive_primPart w387038).ne_zero
  have w543538 : F₀.natDegree ≠ 0 := by
    intro h0
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h0
    exact w061335.not_isUnit (isUnit_C.2 (isPrimitive_primPart w387038 p ⟨Q', hQ'⟩))
  have w137410 : F₀.IsPrimitive := w061335.isPrimitive w543538
  set Q := C w387038.content * Q'
  have w133356 : w387038 = F₀ * Q := by
    conv_lhs => rw [eq_C_content_mul_primPart w387038, hQ']
    ring
  have w307765 : Q ≠ 0 := fun h0 => w360743 (by rw [w133356, h0, mul_zero])
  have w382668 : Q.natDegree < w387038.natDegree := by
    rw [w133356, natDegree_mul w137410.ne_zero w307765]
    omega
  have hQp : w284851 Q := w868320 w115941 ⟨F₀, by rw [w133356, mul_comm]⟩
  have w641860 : w284851 F₀ := w868320 w115941 ⟨Q, w133356⟩
  have w759951 : ∃ w, aeval π Q (g₁ w) ≠ 0 := by
    by_contra! hz
    exact absurd (w159613 Q hQp hz) (not_le.2 w382668)
  have w225853 : ∀ w, aeval π F₀ (aeval π Q (g₁ w)) = 0 := fun w => by
    rw [← Module.End.mul_apply, ← map_mul, ← w133356]
    exact w830132 w
  set g₂ : W →+ V := (aeval π Q).toAddMonoidHom.comp g₁
  have w138871 : ∀ w, g₂ (s w) = π (g₂ w) := fun w => by
    change aeval π Q (g₁ (s w)) = π (aeval π Q (g₁ w))
    rw [w175291]
    exact w974021 π π π.toAddMonoidHom (fun _ => rfl) Q (g₁ w)
  obtain ⟨C₀, hC₀⟩ := w748071 c w795580 hq hrq w451795 π hπ s g₂ w138871 w157548 w537724 hfin w734784 w759951
  have hirr : Irreducible (F₀.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact w137410.irreducible_iff_irreducible_map_fraction_map.1 w061335
  obtain ⟨hd, hM⟩ := w150680 w137410 fun J w513829 => by
    obtain ⟨ψ, w774950, w572745, w363611, hψ⟩ := hC₀ J w513829
    exact ⟨ψ, w774950, w572745, w363611, w426432 c π s g₂ w138871 w157548 hirr w225853 hψ⟩
  refine ⟨F₀, ⟨w641860, hd, hM⟩, ?_⟩
  have hrange : (Set.range fun w => aeval π (F₀ * h) (f w)) = ⇑(aeval π F₀) '' Set.range g₁ := by
    rw [← Set.range_comp]
    congr 1
    funext w
    change aeval π (F₀ * h) (f w) = aeval π F₀ (aeval π h (f w))
    rw [map_mul, Module.End.mul_apply]
  rw [hrange]
  exact w580123 c w795580 π hπ s g₁ w175291 w157548 w537724 F₀ Q w225853 w759951

theorem w970688 (w795580 : w603568) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (w451795 : w874027 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (w157548 : v140306 (⊤ : AddSubgroup W))
    (w537724 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {w355463 : ℕ}
    (w734784 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ w355463 * m ^ g) :
    ∀ (d : ℕ) (l : List ℤ[X]), (∀ P ∈ l, v721114 g P) → dim c (Set.range fun w => aeval π l.prod (f w)) ≤ d →
      ∃ l' : List ℤ[X], (∀ P ∈ l', v721114 g P) ∧ l'.length ≤ l.length + d + 1 ∧ ∀ w, aeval π l'.prod (f w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, -, hP⟩ := w188078 c w795580 hq hrq w451795 π hπ s f hf w157548 w537724 hfin w734784 l.prod hz
    omega
  | succ d ih =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, hPs, hP⟩ := w188078 c w795580 hq hrq w451795 π hπ s f hf w157548 w537724 hfin w734784 l.prod hz
    obtain ⟨l', hl', hlen, hk⟩ := ih (P :: l) (fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hPs
      · exact hl Q hQ) (by rw [List.prod_cons]; omega)
    exact ⟨l', hl', by simp only [List.length_cons] at hlen; omega, hk⟩

omit [IsAlgClosed κ] in
open Classical in
theorem v815322 (A : Set V) : dim c A ≤ r + 1 := by
  unfold dim
  exact Nat.findGreatest_le _

end w387988.w430892.w687076

namespace w387988.w430892
open Polynomial w687076

theorem w630119 : w687076 := by
  intro w795580 G G' w513829 g κ _ _ r n law V _ c q π hq hrq w899180 hπ W _ s f hf w157548 w537724 hfin ⟨w355463, w734784⟩
  have w451795 : w316152.w874027 law ≤ g := Finset.sup_le fun p _ => w899180 p.1 p.2
  obtain ⟨l, hl, hlen, w225853⟩ := w970688 c w795580 hq hrq w451795 π hπ s f hf w157548 w537724 hfin w734784 (r + 1) []
    (by simp) (v815322 c _)
  have hg : l.length ≤ g := by simp only [List.length_nil] at hlen; omega
  obtain ⟨hd, w639332⟩ := w940082 l hg fun P hP => (hl P hP).2
  obtain ⟨w485398, w380577⟩ := w307698 w513829 g
  exact ⟨l.prod, w600215 l fun P hP => (hl P hP).1, ⟨hd.trans w485398, fun i => (w639332 i).trans w380577⟩,
    w225853⟩

end w387988.w430892
