import P.M21129

noncomputable section

open Matrix Topology w341306 Filter

namespace w675311.w776185.w027281

variable {n N k : ℕ} {J B : Type}

structure w265480 (n : ℕ) (G : E k → J → w704041 N) (U : Set (E k)) (B : Type) where
  (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n) (Q : E n × E k → E N) (β : B)
  w779923 : w127666 G Ω D O l L Q
  sub : O ⊆ U

theorem w335579 (l x : E N) (a : ℂ) : w530770 l (a • x) = a * w530770 l x := by simp [w530770]

theorem v044035 (G : E k → J → w704041 N) (U : Set (E k)) (h : B → E N × E k → ℂ) (b : B) (hc : ∀ β x, ∀ t ∈ U, ContinuousAt (h β) (x, t))
    (hs : ∀ β x, ∀ t ∈ U, ∀ a : ℂ, a ≠ 0 → h β (x, t) ≠ 0 → h β (a • x, t) ≠ 0) (cs : ∀ t ∈ U, ∀ x ∈ v439092 (G t), ∀ a : ℂ, a ≠ 0 → a • x ∈ v439092 (G t))
    (ex : ∀ t ∈ U, ∀ x ∈ v439092 (G t), ∃ d : w265480 n G U B, x ∈ d.Ω ∧ t ∈ d.O ∧ w530770 d.l x = 1 ∧ h d.β (x, t) ≠ 0) :
    ∃ (d : ℕ → w265480 n G U B) (A : ℕ → Set (E n × E k)), (∀ i, MeasurableSet (A i) ∧ A i ⊆ (d i).D ×ˢ (d i).O ∧ ∀ z ∈ A i, h (d i).β ((d i).Q z, z.2) ≠ 0 ∧
      ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → (d i').Q z' = a • (d i).Q z → i' = i ∧ z' = z) ∧
      ∀ t ∈ U, ∀ x ∈ v439092 (G t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • (d i).Q (y, t) := by
  classical
  let W : w265480 n G U B → Set (E N × E k) := fun d => {q | q.2 ∈ d.O ∧ w530770 d.l q.1 ≠ 0 ∧ (w530770 d.l q.1)⁻¹ • q.1 ∈ d.Ω ∧ h d.β q ≠ 0}
  have Wo : ∀ d, IsOpen (W d) := fun d => isOpen_iff_mem_nhds.2 fun q ⟨a, b, c, e⟩ => by
    have ci : Continuous fun q : E N × E k => w530770 d.l q.1 := by unfold w530770; fun_prop
    have c2 : ContinuousAt (fun q : E N × E k => (w530770 d.l q.1)⁻¹ • q.1) q := (ci.continuousAt.inv₀ b).smul continuousAt_fst
    filter_upwards [continuousAt_snd.preimage_mem_nhds (d.w779923.w187987.2.2.mem_nhds a), ci.continuousAt.eventually_ne b,
      c2.preimage_mem_nhds (d.w779923.w187987.1.mem_nhds c), (hc d.β q.1 q.2 (d.sub a)).eventually_ne e] with q a b c e using ⟨a, b, c, e⟩
  have w977970 : ∀ d x t (a : ℂ), a ≠ 0 → (x, t) ∈ W d → (a • x, t) ∈ W d := fun d x t a ha ⟨p, q, r, s⟩ =>
    ⟨p, by rw [w335579]; exact mul_ne_zero ha q, by
      rw [w335579, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right₀ ha]; exact r, hs _ _ _ (d.sub p) a ha s⟩
  have w236689 : ∀ d x t (a : ℂ), a ≠ 0 → (a • x, t) ∈ W d → (x, t) ∈ W d := fun d x t a ha p => by
    simpa [ha] using w977970 d _ t a⁻¹ (inv_ne_zero ha) p
  let d₀ : w265480 n G U B := ⟨∅, ∅, ∅, 0, 0, 0, b, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  obtain ⟨T, hT, eT⟩ := TopologicalSpace.isOpen_iUnion_countable W Wo
  obtain ⟨d, hd⟩ := (hT.insert d₀).exists_eq_range (Set.insert_nonempty _ _)
  let C : ℕ → ℕ → Set (E n × E k) := fun i j => (d i).D ×ˢ (d i).O ∩ (fun z => ((d i).Q z, z.2)) ⁻¹' W (d j)
  have Co : ∀ i j, IsOpen (C i j) := fun i j =>
    ((d i).w779923.w464246.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage ((d i).w779923.w187987.2.1.prod (d i).w779923.w187987.2.2) (Wo _)
  refine ⟨d, fun i => C i i \ ⋃ j < i, C i j, fun i => ⟨(Co i i).measurableSet.diff (isOpen_biUnion fun j _ => Co i j).measurableSet, fun z hz => hz.1.1,
    fun ⟨y, t⟩ hz => ⟨hz.1.2.2.2.2, fun i' ⟨y', t'⟩ hz' a e e' => ?_⟩⟩, fun t ht x hx => ?_⟩
  · obtain rfl : t' = t := e
    have m := (d i).w779923.mem y hz.1.1.1 t' hz.1.1.2
    have m' := (d i').w779923.mem y' hz'.1.1.1 t' hz'.1.1.2
    have ha : a ≠ 0 := by
      rintro rfl
      have := m'.2.1
      rw [e', w335579, zero_mul] at this
      exact zero_ne_one this
    obtain rfl : i' = i := by
      rcases lt_trichotomy i' i with c | c | c
      · exact (hz.2 (Set.mem_iUnion₂.2 ⟨_, c, hz.1.1, w236689 _ _ _ a ha (e' ▸ hz'.1.2)⟩)).elim
      · exact c
      · refine (hz'.2 (Set.mem_iUnion₂.2 ⟨_, c, hz'.1.1, ?_⟩)).elim
        have := w977970 _ _ _ a ha hz.1.2
        rwa [← e'] at this
    have := m'.2.1
    rw [e', w335579, m.2.1, mul_one] at this
    rw [this, one_smul] at e'
    exact ⟨rfl, by rw [← m.2.2.1, ← e', m'.2.2.1]⟩
  · have : ∃ i, (x, t) ∈ W (d i) := by
      obtain ⟨c, p, q, r, s⟩ := ex t ht x hx
      have : (x, t) ∈ ⋃ c, W c := Set.mem_iUnion.2 ⟨c, q, by simp [r], by simpa [r] using p, s⟩
      rw [← eT] at this
      obtain ⟨c, hc, m⟩ := Set.mem_iUnion₂.1 this
      obtain ⟨i, rfl⟩ : c ∈ Set.range d := hd ▸ Set.mem_insert_of_mem _ hc
      exact ⟨i, m⟩
    have m := Nat.find_spec this
    have w544947 := fun j => Nat.find_min this (m := j)
    generalize Nat.find this = i at m w544947
    have ha := inv_ne_zero m.2.1
    obtain ⟨p, q⟩ := (d i).w779923.w069986 t m.1 _ ⟨cs t ht x hx _ ha, m.2.2.1⟩ (by rw [w335579, inv_mul_cancel₀ m.2.1])
    refine ⟨i, _, w530770 (d i).l x, ⟨⟨⟨p, m.1⟩, ?_⟩, fun c => ?_⟩, by rw [q, smul_inv_smul₀ m.2.1]⟩
    · rw [Set.mem_preimage, q]
      exact w977970 _ _ _ _ ha m
    · obtain ⟨j, hj, -, c⟩ := Set.mem_iUnion₂.1 c
      rw [Set.mem_preimage, q] at c
      exact w544947 j hj (w236689 _ _ _ _ ha c)

end w675311.w776185.w027281
