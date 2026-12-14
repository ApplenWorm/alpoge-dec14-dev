import P.M29592

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

theorem w974681.over {t : Ω} {b : w267866 L t} {V : ValuationSubring K} (h : w974681 b.1 V) : Over L Ω V := fun c => by
  apply h
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem w109430 : Over L Ω (⊤ : ValuationSubring K) := fun _ => ValuationSubring.mem_top _

theorem w534867.mul {S T : Finset F} (h : w534867 S) (h' : w534867 T) : w534867 (S * T) :=
  let ⟨s, hs, h0⟩ := h
  let ⟨s', hs', w918091⟩ := h'
  ⟨s * s', Finset.mul_mem_mul hs hs', mul_ne_zero h0 w918091⟩

theorem w605692 : w534867 (1 : Finset F) := ⟨1, Finset.one_mem_one, one_ne_zero⟩

theorem w556082 (u : F) : w534867 ({1, u} : Finset F) := ⟨1, by simp, one_ne_zero⟩

theorem w534867.pow {S : Finset F} (h : w534867 S) (n : ℕ) : w534867 (S ^ n) := by
  induction n with
  | zero => simpa using w605692
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem w534867.v227210 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, w534867 (S i)) : w534867 (∏ i ∈ s, S i) :=
  Finset.prod_induction _ _ (fun _ _ => w534867.mul) w605692 h

theorem w534867.v164908 {S : Finset F} (h : w534867 S) : (fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, h0⟩

section Mem

variable {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {V : ValuationSubring K}
  {γ γ' : V.ValueGroup} {G G' : Set W} {w : W}

theorem w524130 {c : K} {g : W} (hg : g ∈ G) (hc : V.valuation c ≤ γ) : c • g ∈ v509008 V γ G :=
  AddSubgroup.subset_closure ⟨c, g, hg, hc, rfl⟩

theorem w033197 {g : W} (hg : g ∈ G) : g ∈ v509008 V 1 G := by
  simpa using w524130 (V := V) (γ := 1) (c := 1) hg (by simp)

theorem w874486 {H : AddSubgroup W} (h : ∀ c : K, ∀ g ∈ G, V.valuation c ≤ γ → c • g ∈ H) : v509008 V γ G ≤ H :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨c, g, hg, hc, e⟩ => e ▸ h c g hg hc

theorem w797159 (h : γ ≤ γ') (hG : G ⊆ G') : v509008 V γ G ≤ v509008 V γ' G' :=
  w874486 fun _ _ hg hc => w524130 (hG hg) (hc.trans h)

theorem v981480 (a : K) (ha : V.valuation a * γ ≤ γ') (h : w ∈ v509008 V γ G) : a • w ∈ v509008 V γ' G :=
  w874486 (H := (v509008 V γ' G).comap (DistribSMul.toAddMonoidHom W a)) (fun c g hg hc => by
    change a • c • g ∈ v509008 V γ' G
    rw [smul_smul]
    exact w524130 hg (by rw [map_mul]; exact (mul_le_mul' le_rfl hc).trans ha)) h

theorem w909118 (hG : ∀ g ∈ G, g ∈ v509008 V γ' G') : v509008 V γ G ≤ v509008 V (γ * γ') G' :=
  w874486 fun c g hg hc => v981480 c (mul_le_mul' hc le_rfl) (hG g hg)

theorem v501117 (f : W →ₗ[K] W') (h : w ∈ v509008 V γ G) : f w ∈ v509008 V γ (f '' G) :=
  w874486 (H := (v509008 V γ (f '' G)).comap f.toAddMonoidHom) (fun c g hg hc => by
    change f (c • g) ∈ v509008 V γ (f '' G)
    rw [map_smul]
    exact w524130 ⟨g, hg, rfl⟩ hc) h

theorem v622157 (f : W →ₗ[K] W') {z : W'} (h : z ∈ v509008 V γ (f '' G)) : ∃ w ∈ v509008 V γ G, f w = z :=
  w874486 (H := (v509008 V γ G).map f.toAddMonoidHom) (fun c _ hg hc => by
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨c • g, w524130 hg hc, by simp⟩) h

theorem v361618 (h : w ∈ v509008 V γ G) : w ∈ Submodule.span K G :=
  w874486 (H := (Submodule.span K G).toAddSubgroup) (fun c _ hg _ => Submodule.smul_mem _ c (Submodule.subset_span hg)) h

theorem v522662 {S : Set K} {a : K} (hS : ∀ s ∈ S, V.valuation s ≤ γ') (h : a ∈ v509008 V γ S) :
    V.valuation a ≤ γ * γ' := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul' hc (hS g hg)
  | zero => simp
  | add _ _ _ _ h h' => exact V.valuation.map_add_le h h'
  | neg _ _ h => rwa [Valuation.map_neg]

theorem v674953 {G : Finset W} : w ∈ v509008 V γ (G : Set W) ↔
    ∃ c : W → K, (∀ g ∈ G, V.valuation (c g) ≤ γ) ∧ w = ∑ g ∈ G, c g • g := by
  refine ⟨fun h => ?_, fun ⟨c, hc, e⟩ => e ▸ sum_mem fun g hg => w524130 hg (hc g hg)⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    refine ⟨fun z => if z = g then c else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = g <;> simp [h, hc]
    · simp [ite_smul, Finset.mem_coe.mp hg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    exact ⟨c + c', fun g hg => V.valuation.map_add_le (hc g hg) (hc' g hg), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨-c, fun g hg => by simpa using hc g hg, by simp⟩

theorem w439119 {G : Finset W} : w ∈ w502884 G V ↔ w ∈ v509008 V 1 (G : Set W) := by
  refine ⟨fun h => ?_, fun h => w874486 (H := (w502884 G V).toAddSubgroup) (fun c g hg hc => ?_) h⟩
  · induction h using Submodule.span_induction with
    | mem g hg => exact w033197 hg
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul a _ _ h => exact v981480 (a : K) (by simp) h
  · exact (w502884 G V).smul_mem ⟨c, (V.valuation_le_one_iff c).mp hc⟩ (Submodule.subset_span hg)

theorem v617376 {A : Type} [CommRing A] [Algebra K A] {G G' : Set A} {a a' : A} (h : a ∈ v509008 V γ G)
    (h' : a' ∈ v509008 V γ' G') : a * a' ∈ v509008 V (γ * γ') (G * G') := by
  refine w874486 (H := (v509008 V (γ * γ') (G * G')).comap (AddMonoidHom.mulRight a')) (fun c g hg hc => ?_) h
  change c • g * a' ∈ v509008 V (γ * γ') (G * G')
  rw [smul_mul_assoc]
  refine v981480 c (mul_le_mul' hc le_rfl) (w797159 le_rfl ?_ (v501117 (LinearMap.mulLeft K g) h'))
  rintro _ ⟨g', hg', rfl⟩
  exact Set.mul_mem_mul hg hg'

end Mem

variable [Algebra F K]

theorem w534867.v825352 {S : Finset F} (h : w534867 S) : (algebraMap F K ∘ fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, by simpa using h0⟩

theorem w536948 : w709880 K ([] : List F) = 0 := rfl

theorem w504504 (u : F) (l : List F) : w709880 K (u :: l) = v510590 K {1, u} + w709880 K l := rfl

theorem w778945 (l l' : List F) : w709880 K (l ++ l') = w709880 K l + w709880 K l' := by simp [w709880]

theorem w697937 {σ : Type} [Fintype σ] (M : σ → v445937 K) (α β : σ →₀ ℕ) : mono M (α + β) = mono M α + mono M β := by
  simp [mono, add_smul, Finset.sum_add_distrib]

theorem w947218 {σ : Type} [Fintype σ] (M : σ → v445937 K) (i : σ) : mono M (Finsupp.single i 1) = M i := by
  simp [mono, Finsupp.single_apply, ite_smul]

theorem w810414 {σ : Type} [Fintype σ] (M : σ → v445937 K) (E : v445937 K) (α : σ →₀ ℕ) :
    mono (fun i => M i + E) α = mono M α + ((∑ i, α i : ℕ) : ℚ) • E := by
  simp [mono, Finset.sum_add_distrib, Finset.sum_smul]

variable {t : Ω} {x : K} {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ}

theorem w613959 (hB : w706670 L t x B) {S : Finset F} (h : w534867 S) {D : v445937 K} (hD : w618655 L Ω D) : 0 ≤ B (v510590 K S) D := by
  obtain ⟨T, -, e⟩ := w890947 (h.v825352 (K := K))
  rw [v510590, e]
  exact hB.w301740 T D hD

variable [IsAlgClosed K]

theorem w451786 {S : Finset F} (h : w534867 S) (V : ValuationSubring K) :
    v115716 (v510590 K S) V = S.sup fun s => V.valuation (algebraMap F K s) := by
  rw [v510590, w546479 h.v825352]
  exact Finset.sup_attach S fun s => V.valuation (algebraMap F K s)

theorem w356637 {S : Finset F} (h : w534867 S) (V : ValuationSubring K) {s : F} (hs : s ∈ S) :
    V.valuation (algebraMap F K s) ≤ v115716 (v510590 K S) V :=
  w451786 h V ▸ Finset.le_sup (f := fun s => V.valuation (algebraMap F K s)) hs

theorem w859990 {S : Finset F} (h : w534867 S) (V : ValuationSubring K) :
    ∃ s ∈ S, V.valuation (algebraMap F K s) = v115716 (v510590 K S) V := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S ⟨_, h.choose_spec.1⟩ fun s => V.valuation (algebraMap F K s)
  exact ⟨s, hs, by rw [w451786 h, e]⟩

theorem w538253 (u : F) (V : ValuationSubring K) : v115716 (v510590 K {1, u}) V = max 1 (V.valuation (algebraMap F K u)) := by
  simp [w451786 (w556082 u)]

theorem w577806 (t : Ω) (V : ValuationSubring K) : v115716 (v892529 K t) V = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [v892529, w546479 (Function.ne_iff.mpr ⟨0, by simp⟩)]
  simp [Fin.univ_succ]

theorem w445680 (V : ValuationSubring K) : v115716 (v510590 K (1 : Finset F)) V = 1 := by
  obtain ⟨s, hs, e⟩ := w859990 (K := K) (w605692 (F := F)) V
  rw [← e, Finset.mem_one.mp hs]; simp

theorem w633515 {S T : Finset F} (h : w534867 S) (h' : w534867 T) (V : ValuationSubring K) :
    v115716 (v510590 K (S * T)) V = v115716 (v510590 K S) V * v115716 (v510590 K T) V := by
  apply le_antisymm
  · obtain ⟨s, hs, e⟩ := w859990 (K := K) (h.mul h') V
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
    rw [← e, map_mul, map_mul]
    exact mul_le_mul' (w356637 h V ha) (w356637 h' V hb)
  · obtain ⟨a, ha, e⟩ := w859990 (K := K) h V
    obtain ⟨b, hb, e'⟩ := w859990 (K := K) h' V
    rw [← e, ← e', ← map_mul, ← map_mul]
    exact w356637 (h.mul h') V (Finset.mul_mem_mul ha hb)

theorem w063729 {S : Finset F} (h : w534867 S) (n : ℕ) (V : ValuationSubring K) :
    v115716 (v510590 K (S ^ n)) V = v115716 (v510590 K S) V ^ n := by
  induction n with
  | zero => simp [w445680]
  | succ n ih => rw [pow_succ, w633515 (h.pow n) h, ih, pow_succ]

theorem w248748 {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, w534867 (S i)) (V : ValuationSubring K) :
    v115716 (v510590 K (∏ i ∈ s, S i)) V = ∏ i ∈ s, v115716 (v510590 K (S i)) V := by
  induction s using Finset.induction_on with
  | empty => simp [w445680]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, w534867 (S j) := fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, w633515 (h i (by simp)) (w534867.v227210 s h'), ih h']

theorem w091995 {J : Type} [Fintype J] {S : J → Finset F} (h : ∀ j, w534867 (S j)) (α : J →₀ ℕ) :
    w694117 L Ω (mono (fun j => v510590 K (S j)) α) (v510590 K (∏ j, S j ^ α j)) := fun V _ => by
  rw [w622667, w248748 _ fun j _ => (h j).pow _]
  exact Finset.prod_congr rfl fun j _ => (w063729 (h j) _ V).symm

theorem w583926 {S : Finset F} (h : w534867 S) : w618655 L Ω (v510590 K S) :=
  let ⟨s, hs, h0⟩ := h
  w508209.mpr ⟨algebraMap F K s, by simpa using h0, fun V _ => w356637 h V hs⟩

theorem w565869 (l : List F) : ∃ S : Finset F, w534867 S ∧ w694117 L Ω (w709880 K l) (v510590 K S) := by
  induction l with
  | nil => exact ⟨1, w605692, fun V _ => by rw [w536948, w402296, w445680]⟩
  | cons u l ih =>
    obtain ⟨S, h, e⟩ := ih
    exact ⟨{1, u} * S, (w556082 u).mul h, fun V hV => by rw [w504504, w962835, w633515 (w556082 u) h, e V hV]⟩

omit [IsAlgClosed K] in
theorem v282432.congr {N N' : v445937 K} (h : v282432 L Ω F N) (e : w694117 L Ω N' N) : v282432 L Ω F N' :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨S, T, a, b, fun V hV => (e V hV).trans (c V hV)⟩

theorem w673287 {S : Finset F} (h : w534867 S) : v282432 L Ω F (v510590 K S) :=
  ⟨S, 1, h, w605692, fun V _ => by rw [w247293, w445680, div_one]⟩

omit [IsAlgClosed K] in
theorem w167631 : v282432 L Ω F (0 : v445937 K) := ⟨1, 1, w605692, w605692, fun V _ => by rw [sub_self]⟩

theorem v282432.add {N N' : v445937 K} (h : v282432 L Ω F N) (h' : v282432 L Ω F N') : v282432 L Ω F (N + N') :=
  let ⟨S, T, a, b, c⟩ := h
  let ⟨S', T', a', b', c'⟩ := h'
  ⟨S * S', T * T', a.mul a', b.mul b', fun V hV => by
    rw [w962835, c V hV, c' V hV, w247293, w247293, w247293, w633515 a a', w633515 b b', div_mul_div_comm]⟩

theorem v282432.v480196 {N : v445937 K} (h : v282432 L Ω F N) : v282432 L Ω F (-N) :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨T, S, b, a, fun V hV => by rw [w176966, c V hV, w247293, w247293, inv_div]⟩

theorem v282432.v121055 {N N' : v445937 K} (h : v282432 L Ω F N) (h' : v282432 L Ω F N') : v282432 L Ω F (N - N') := by
  simpa only [sub_eq_add_neg] using h.add h'.v480196

theorem v282432.v246168 {N : v445937 K} (h : v282432 L Ω F N) (n : ℕ) : v282432 L Ω F ((n : ℚ) • N) := by
  induction n with
  | zero => simpa using w167631
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem v282432.mono {σ : Type} [Fintype σ] {M : σ → v445937 K} (h : ∀ i, v282432 L Ω F (M i)) (α : σ →₀ ℕ) :
    v282432 L Ω F (mono M α) :=
  Finset.sum_induction _ _ (fun _ _ => v282432.add) w167631 fun i _ => (h i).v246168 _

theorem w405218 (l : List F) : v282432 L Ω F (w709880 K l) :=
  let ⟨_, h, e⟩ := w565869 (L := L) (Ω := Ω) (K := K) l
  (w673287 h).congr e

theorem w333087 (l : List F) : w618655 L Ω (w709880 K l) :=
  let ⟨_, h, e⟩ := w565869 (L := L) (Ω := Ω) (K := K) l
  e.v957874.w243037 (w583926 h)

variable [Algebra Ω F] [IsScalarTower Ω F K] {y : F}

omit [IsAlgClosed K] in
theorem w581554 (hx : v696127 Ω x) (hy : algebraMap F K y = x) : w345138 Ω [y] := fun u hu c e => by
  rw [List.mem_singleton.mp hu] at e
  apply hx.trans
  rw [← hy, e, ← IsScalarTower.algebraMap_apply]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed K] in
theorem v625252 [w030724 Ω F] (hc : w325526) (hx : v696127 Ω x) (hy : algebraMap F K y = x) :
    (1 : ℝ) ≤ finrank Ω⟮y⟯ F := by
  have := (hc.w438562 Ω F y (w581554 hx hy y (by simp))).1
  exact_mod_cast Module.finrank_pos

omit [IsAlgClosed K] in
theorem w389409 (N : v445937 K) : v556251 Ω (v532100 F N) := fun V =>
  ⟨by simp [v532100], fun a ha b hb => by simpa [v532100] using V.valuation.map_add_le ha hb, fun c hc a ha => by
    simp only [v532100, Set.mem_setOf_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)).trans ha⟩

omit [IsScalarTower Ω F K] in
theorem w070468 (N : v445937 K) : v001272 L Ω F (fun D => v532100 F (N + D)) fun _ : Unit => N where
  w118672 D D' h V hV := by simp only [v532100, w962835, h V hV]
  down D u V φ h h' := by
    simp only [v532100, Set.mem_setOf_eq, ← add_assoc, w962835 (N + D), w538253, smul_eq_mul, map_mul] at h h' ⊢
    rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
    · rwa [max_eq_left hu, mul_one] at h
    · rw [max_eq_right hu, mul_comm] at h'
      exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hu)
  up D u V φ h ψ h' := by
    simp only [v532100, Set.mem_setOf_eq, ← add_assoc, w962835 (N + D), w538253, smul_eq_mul, map_add] at h h' ⊢
    refine V.valuation.map_add_le (h.trans (le_mul_of_one_le_right' (le_max_left _ _))) ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul' h' (le_max_right _ _)
  w582376 := ⟨inferInstance, fun _ => LinearMap.id, fun _ _ _ _ h => ⟨fun h => h (), fun _ _ => h⟩⟩

end w439130.w893729.w657597
