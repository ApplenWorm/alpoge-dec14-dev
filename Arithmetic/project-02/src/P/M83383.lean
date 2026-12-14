import P.M98970
import P.M46365

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module Height
open w439130.w733592.w726078 w439130.w733592.w254250

namespace w439130.w633140

variable {L K F F' N : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra F L] [Field F'] [Algebra F' L]
  [Field N] {X : v827334 L K}

theorem w793652.w675422 {s : v294081 K F} {y : Fin (X.M + 1) → F} (hc : w793652 X s.A s.φ y) {π : v294081 F N}
    (hπ : w733592.w399005 π) {a : K} (ha : a ∈ w700020 X F) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  have zero : ∀ c (h : c ∈ s.A), s.φ ⟨c, h⟩ = 0 → c ∈ (comp π s).A ∧ (comp π s).val c = 0 := fun c h h0 => by
    have w573381 : s.val c = 0 := (w557432 s h).trans h0
    exact ⟨w585182.2 ⟨h, w573381 ▸ zero_mem _⟩, by rw [w939580, w573381, w390056]⟩
  rcases hc.1 a ha with h | ⟨h, h0⟩
  · rcases hc.1 a⁻¹ (inv_mem ha) with h' | ⟨h', h0⟩
    · exact w155984 hπ h h'
    · exact Or.inl (by simpa using (zero _ h' h0).1)
  · exact Or.inr (zero _ h h0)

theorem w653730.map [DecidableEq F'] {Δ : w546665 X} {T : Finset F} {y : Fin (X.M + 1) → F} (ψ : F →+* F')
    (hψ : ∀ a, algebraMap F' L (ψ a) = algebraMap F L a) (h : w653730 Δ T y) :
    w653730 Δ (T.image ψ) (ψ ∘ y) := by
  obtain ⟨hy, a, ha, h⟩ := h
  have e : algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y := funext fun i => hψ _
  refine ⟨e ▸ hy, fun j l => ψ (a j l), fun j l => by rw [e, hψ, ha], fun O hT j b hb hO => ?_⟩
  have w573381 : ∀ l, ψ (a j l) / (ψ ∘ y) b ^ Δ.deg j = ψ (a j l / y b ^ Δ.deg j) := fun l => by simp
  simp only [w573381]
  rcases h (O.comap ψ) (fun c hc => hT _ (Finset.mem_image_of_mem _ hc)) j b (fun h0 => hb (by simp [h0]))
    (fun i => by simpa [ValuationSubring.mem_comap] using hO i) with ⟨l, hl⟩ | ⟨x, hx, hl⟩
  · exact Or.inl ⟨l, not_lt.1 fun h' => not_lt.2 hl ((w108203 ψ O _).2 h')⟩
  · refine Or.inr ⟨ψ x, (w108203 ψ O x).1 hx, fun l => ?_⟩
    have := (w637928 ψ O ((a j l / y b ^ Δ.deg j) ^ Δ.weight j) (x ^ Δ.level)).1
      (by rw [map_pow, map_pow]; exact hl l)
    rwa [map_pow ψ, map_pow ψ, map_pow, map_pow] at this

theorem w693740 [CharZero L] [CharZero F] (hF : (⊤ : IntermediateField ℚ F).FG) (A : Finset L) :
    ∃ (F' : IntermediateField ℚ L) (ψ : F →+* F'), (⊤ : IntermediateField ℚ F').FG ∧
      (∀ a, algebraMap F' L (ψ a) = algebraMap F L a) ∧ ∀ a ∈ A, a ∈ Set.range (algebraMap F' L) := by
  classical
  obtain ⟨s, hs⟩ := hF
  let F' := IntermediateField.adjoin ℚ ((A ∪ s.image (algebraMap F L) : Finset L) : Set L)
  have hmem : ∀ a, algebraMap F L a ∈ F' := fun a => by
    have hle : IntermediateField.adjoin ℚ (s : Set F) ≤ F'.comap (algebraMap F L).toRatAlgHom :=
      IntermediateField.adjoin_le_iff.2 fun c hc => IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)))
    exact hle (hs ▸ trivial)
  exact ⟨F', (algebraMap F L).codRestrict F' hmem,
    (IntermediateField.fg_top_iff).2 (IntermediateField.essFiniteType_iff.2 ⟨_, rfl⟩), fun _ => rfl, fun a ha =>
      ⟨⟨a, IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.2 (Finset.mem_union_left _ ha))⟩, rfl⟩⟩

theorem w495405 : w016450 := by
  classical
  intro smooth w663608 w144373 L K _ _ _ _ X Δ p m E Y τ f w065407 w655835 w423081
  obtain ⟨r, t, w997872, G₀, -, hT₀, hrel⟩ := w475743 w663608 L K X Δ p m E τ f (Finset.univ.image Y.x) w655835 w423081
  obtain ⟨G, g, hG, w748697, hbo⟩ := w144373 L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X w065407
  let w753229 : Finset K := w997872 ∪ G₀.image (fun a : E => (a : K)) ∪
    Finset.univ.image (fun w560522 : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn w560522.1 w560522.2))
  obtain ⟨A₁, hA₁⟩ := w663608 L K (Set.range X.x) w753229
  suffices H : ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      (∀ a ∈ A₀ ∪ A₁ ∪ Finset.univ.image t, a ∈ Set.range (algebraMap F L)) →
        w403504 X Y G {y | w653730 Δ T y} by
    refine ⟨G, g, hG, w748697, fun F _ _ _ T hF => ?_⟩
    obtain ⟨F', ψ, hF', hψ, hA⟩ := w693740 hF (A₀ ∪ A₁ ∪ Finset.univ.image t)
    refine (H F' (T.image ψ) hF' hA).subset fun Q ⟨hQ, y, hy, e, q, c, hq⟩ =>
      ⟨hQ, ψ ∘ y, w653730.map ψ hψ hy, e, q, c, fun i => ?_⟩
    rw [show algebraMap F' L ∘ ψ ∘ y = algebraMap F L ∘ y from funext fun i => hψ _]
    exact hq i
  intro F _ _ _ T w133356 hAF
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w799057 : ∀ a ∈ w753229, a ∈ w700020 X F := fun a ha => w554026
    ((hA₁ F (fun a ha => hAF a (by simp [ha])) a ha).1 (by rw [X.w501751]; trivial))
  choose w001921 htF using fun i => hAF (t i) (by simp)
  obtain ⟨r', t', ht'⟩ := w951753 w133356
  obtain ⟨h, w757551, w767044, hA⟩ := w733592.w995103 F (Fin r') t' (T ∪ Finset.univ.image w001921)
    (fun a _ => v248178 ht' a)
  choose w230289 w050874 using hrel
  let B : ℕ → ℝ := fun d => max w757551 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (w230289 d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ G₀} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := w733592.w283784 w733592.w811912 w733592.w182990
    F ι r' t' C w133356 ht'
  have w897560 : ∀ i, Y.x i ∈ G₀ := fun i => hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine (hfin.image fun σ => Submodule.span L {fun i => algebraMap F L (σ (Sum.inl ⟨Y.x i, w897560 i⟩))}).of_injOn
    (f := Projectivization.submodule) ?_ Projectivization.submodule_injective.injOn
  rintro Q ⟨w180066, y, hy, hmaps⟩
  obtain ⟨R, φ, w362383⟩ := hA₀ F (fun a ha => hAF a (by simp [ha])) y hy.1
  let s : v294081 K F := ⟨R, φ⟩
  have w928715 : w793652 X s.A s.φ y := w362383
  obtain ⟨w307765, w835036, w108896⟩ := hbo F R φ y Q.rep hy.1 w362383 hmaps w180066
  have w385270 : ∀ a ∈ G₀, (a : K) ∈ w700020 X F := fun a ha => w799057 _ (by simp [w753229, ha])
  have w477813 : ∀ a ∈ G₀, (a : K) ∈ s.A := fun a ha => w835036 a ha (w385270 a ha)
  have htv : ∀ i, s.val (algebraMap L K (t i)) = w001921 i := fun i => htF i ▸ (w928715.w154774 (w001921 i)).2
  let σ : ι → F := fun
    | Sum.inl a => s.val (a.1 : K)
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => w001921 i
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro N _ _ π hπ w806829 w207997 i
    have hL := w441119 N
    set ℓ := Real.log |(discr N : ℝ)|
    set d := finrank ℚ N
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := w207997 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ w757551 * (d + H) → X ≤ B d * (1 + ℓ + H) := by
      intro X hX
      have h1 : w757551 * (d + H) ≤ max w757551 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + ℓ + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right w757551 0)
      calc X ≤ max w757551 0 * (d + H) := hX.trans h1
        _ ≤ max w757551 0 * ((d + 1) * (1 + ℓ + H)) := h3
        _ = B d * (1 + ℓ + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image w001921, a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + ℓ + H) := fun a ha w026964 =>
      hB _ (hA N π w806829 hinv a (Set.mem_insert_of_mem _ ha) w026964)
    have hBC : B d * (1 + ℓ + H) ≤ C d * (1 + ℓ + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have w108892 : ∀ c ∈ T, c ∈ π.A := fun c hc => w207997 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := w050874 d N (comp π s) (T.image π.val) rfl
        (fun a ha => w928715.w675422 hπ (w799057 a (by simp [w753229, ha])))
        (fun a ha => w585182.2 ⟨w477813 a ha, w207997 (Sum.inl ⟨a, ha⟩)⟩)
        (w746864 (k := F) hπ fun c => (w928715.w154774 c).2)
        (fun w hw => w949724 L K X Δ F N s π y T w w928715 hy hπ
          (fun j l => w799057 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
          fun c hc => ⟨w108892 c hc, hw _ (Finset.mem_image_of_mem _ hc)⟩) a ha
      simp only [w939580, htv] at key
      have hS1 : ∑ i, logHeight₁ (π.val (w001921 i)) ≤ r * (B d * (1 + ℓ + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (w001921 i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
            (w207997 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + ℓ + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (w108892 c hc)
        simpa using this
      have hW : 1 + ℓ ≤ 1 + ℓ + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + ℓ + ∑ i, logHeight₁ (π.val (w001921 i)) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + ℓ + H) := by nlinarith
      have hS : 0 ≤ 1 + ℓ + ∑ i, logHeight₁ (π.val (w001921 i)) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val (a : K))) ≤ w230289 d * (1 + ℓ + ∑ i, logHeight₁ (π.val (w001921 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (w230289 d) 0 * (1 + ℓ + ∑ i, logHeight₁ (π.val (w001921 i)) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (w230289 d) 0 * ((1 + (r + T.card) * B d) * (1 + ℓ + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (w230289 d) 0 * (1 + (r + T.card) * B d) * (1 + ℓ + H) := by ring
        _ ≤ C d * (1 + ℓ + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (w207997 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        (w207997 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA N π w806829 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · have hQ : Q.rep = Q.rep 0 • fun i => algebraMap F L (s.val (Y.x i : K)) := funext fun i => by
      obtain ⟨hm, hi⟩ := w108896 i (w385270 _ (w897560 i))
      rw [Pi.smul_apply, smul_eq_mul, w557432 s hm]
      exact hi
    rw [Q.submodule_eq, hQ, Submodule.span_singleton_smul_eq w307765.isUnit]

end w439130.w633140
