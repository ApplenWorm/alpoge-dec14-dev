module
public import P.M56310
import P.M33526

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

variable {R : w913560} {δ : ℝ} {a b c : ℕ → ℕ} (h : w839332 R δ a b c) {k : w016332} (hk : k.w244226)
  (ha : (v921748.fin a).depth R < k.w230125) (F : w143184 R k.r₀ a b c)

private def w799956 (R : w913560) (t : ℝ≥0) (u : v998482) : Prop :=
  R.v860484 u ∧ R.v115716 (fun i => Real.log (max 1 |(u i : ℝ)|)) < t

private theorem w765851 {t : ℝ≥0} (ht : 0 < t) : w799956 R t 0 := by
  simpa [w799956] using w755063 R (τ := fun _ => t) (fun _ => ht) 0 0

include h in
private theorem w782529 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : (v921748.fin u).depth R < t) :
    w799956 R t (w220534 u) := by
  obtain ⟨h₁, -, -, h₂⟩ := h.w501957 hu
  exact ⟨h₁, h₂ ▸ ht⟩

include h in
private theorem w354102 {t : ℝ≥0} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (ht : 1 / 2 < t) :
    w799956 R t (w220534 u) :=
  w782529 h hu ((h.w501957 hu).2.2.1.trans_lt (by exact_mod_cast ht))

include h in
private theorem w395750 (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have h₁ := h.pos i
  have h₂ := h.add i
  fin_cases v <;> simp <;> omega

include h in
private theorem w596169 (f : F.ι) :
    (∀ i, 0 < F.u f i ∧ F.u f i ≤ c i) ∧ ∀ i, 0 < F.u' f i ∧ F.u' f i ≤ c i := by
  have key : ∀ i, 0 < F.u f i ∧ F.u f i ≤ c i ∧ 0 < F.u' f i ∧ F.u' f i ≤ c i := fun i => by
    obtain ⟨w573381, hc⟩ := w395750 h (F.v f) i
    rw [F.eq f i] at w573381 hc
    have he : F.e f ≠ 0 := by have := (F.he f).1; omega
    have hu' := Nat.pos_of_mul_pos_left w573381
    have hu := Nat.pos_of_mul_pos_right w573381
    exact ⟨Nat.pos_of_ne_zero fun h₀ => by simp [h₀, he] at hu,
      (Nat.le_self_pow he _).trans ((Nat.le_mul_of_pos_right _ hu').trans hc), hu', (Nat.le_mul_of_pos_left _ hu).trans hc⟩
  exact ⟨fun i => ⟨(key i).1, (key i).2.1⟩, fun i => (key i).2.2⟩

private theorem w270426 {k : w016332} {x : w300491 v998482} (h₀ : w799956 R k.w230125 (x 0)) (h₁ : w799956 R k.w683657 (x 1))
    (h₂ : w799956 R k.w230125 (x 2)) (h₃ : w799956 R k.w683657 (x 3)) (h₄ : w799956 R 1 (x 4)) (h₅ : w799956 R 1 (x 5))
    (h₆ : w799956 R (3 / 2) (x 6)) : w668408 R k.τ x := by
  intro l
  fin_cases l
  exacts [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

include h hk ha in
theorem w068832 : w668408 R k.τ (z₁ a b) ∧ w668408 R k.τ (z₂ a b) ∧ (∀ f, w668408 R k.τ (w733844 a b (F.u f) (F.u' f))) ∧
    ∀ v, w668408 R k.τ (w011396 a b (![a, b, c] v)) := by
  have hA : w799956 R k.w230125 (w220534 a) := w782529 h (w395750 h 0) ha
  have hB : w799956 R k.w683657 (w220534 b) := w354102 h (w395750 h 1) hk.w683657.1
  have hb : 0 < k.w683657 := lt_trans (by norm_num) hk.w683657.1
  refine ⟨w270426 hA hB (w765851 hk.w230125.1) (w765851 hb) (w765851 one_pos) (w765851 one_pos)
      (w765851 (by norm_num)), w270426 hA hB hA hB (w765851 one_pos) (w765851 one_pos)
      (w765851 (by norm_num)), fun f => ?_, fun v => ?_⟩
  · obtain ⟨hu, hu'⟩ := w596169 h F f
    exact w270426 hA hB (w765851 hk.w230125.1) (w765851 hb) (w354102 h hu (by norm_num))
      (w354102 h hu' (by norm_num)) (w354102 h hu (by norm_num))
  · exact w270426 hA hB hA hB (w765851 one_pos) (w765851 one_pos) 
      (w354102 h (w395750 h v) (by norm_num))

private theorem w296569 {α : Type} {q : α → Prop} {x y : w689164 α} : (x ⊔ y).v783589 q ↔ x.v783589 q ∧ y.v783589 q := Iff.rfl

private theorem w724803 {P : w051766 (w300491 v998482) → Prop} (h₁ : ∀ f, 0 < k.g (F.e f) → ∀ q ∈ k.w042858 F f, P q)
    (h₂ : ∀ v, ∀ q ∈ k.w524751 a b c v, P q) : ∀ q ∈ k.w140197 F, P q := by
  intro q hq
  simp only [w016332.w140197, List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_filter] at hq
  rcases hq with (⟨f, ⟨-, hf⟩, hq⟩ | hq) | hq
  exacts [h₁ f hf q hq, h₂ 1 q hq, h₂ 2 q hq]

include h hk ha in
theorem w209957 : ∀ q ∈ k.v761359 a b :: k.w140197 F,
    (q.1.v783589 fun x => x.v364617 ∧ x.w668408 R k.τ) ∧ q.2.v783589 fun x => x.v364617 ∧ x.w668408 R k.τ := by
  obtain ⟨h₁, h₂, hf, w573381⟩ := w068832 h hk ha F
  have hθ := hk.θ.le
  have w511638 : ∀ {z T θ}, w668408 R k.τ z → T.Nonempty → 0 ≤ θ →
      (w689164.atom (w667447.t z T θ)).v783589 fun x : w667447 (w300491 v998482) => x.v364617 ∧ x.w668408 R k.τ :=
    fun hz hT hθ => (w689164.w902125 _ _).2 ⟨⟨hT, hθ⟩, hz⟩
  have hH : (k.h : w689164 (w667447 (w300491 v998482))).v783589 fun x => x.v364617 ∧ x.w668408 R k.τ :=
    (w689164.w902125 _ _).2 ⟨w016332.w640724 hθ, trivial⟩
  have hU := Finset.univ_nonempty (α := Fin 7)
  refine List.forall_mem_cons.2 ⟨⟨w511638 h₂ hU hθ, hk.w016595 R hk.w435599⟩, w724803 F (fun f _ q hq => ?_) (fun v q hq => ?_)⟩
  · simp only [w016332.w042858, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨w511638 h₁ w361564 (by linarith), w296569.2 ⟨w511638 (hf f) w361564 (by linarith), hH⟩⟩
    · exact ⟨w511638 (hf f) w361564 (by linarith), hk.w016595 R (hk.w191703 _ _)⟩
    · exact ⟨w511638 (hf f) w361564 (by linarith), w511638 (hf f) (Finset.singleton_nonempty _) (by linarith)⟩
  · simp only [w016332.w524751, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨w511638 h₂ hU hθ, w296569.2 ⟨w511638 (w573381 v) hU (by linarith), hH⟩⟩
    · exact ⟨w511638 (w573381 v) hU (by linarith), w296569.2 ⟨w511638 h₁ w361564 (by linarith), hH⟩⟩
    · exact ⟨w511638 (w573381 v) hU (by linarith), hk.w016595 R (hk.w948675 v)⟩
    · exact ⟨w511638 (w573381 v) hU (by linarith), w511638 (w573381 v) (Finset.singleton_nonempty _) (by linarith)⟩

variable {D : w453802} {p : ℕ} [Fact p.Prime] {N : ℝ} (hF : k.w872074 D p N) (i : ℕ)

include h hk hF in
private theorem w713632 (f : F.ι) (hf : 0 < k.g (F.e f)) : ∀ q ∈ k.w042858 F f,
    D p k.n N (q.1.map (w667447.map (v163401 i _))) (q.2.map (w667447.map (v163401 i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [w016332.w042858, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hF.w778808 _ _ v122109 v122109 _ subset_rfl
      (fun l _ hl => by simp only [v163401, w445019 a b (F.u f) (F.u' f) hl]) (by linarith)
  · show D p k.n N (.atom (.t (v163401 i _ (w733844 a b (F.u f) (F.u' f))) v122109 (3 * k.θ + k.θ)))
      ((up v998482 (k.a (F.v f) (F.e f))).map (w667447.map (v163401 i _))) = 0
    rw [w895994, w176843 i _ (h.add i) (F.eq f i), show 3 * k.θ + k.θ = 4 * k.θ by ring]
    exact hF.w295892 (F.v f, F.e f) (w016332.w172577 (F.he f) hf) _
  · exact hF.free _ _ {6} v122109 _ (by decide) (fun _ _ => rfl) (by linarith)

include h hk hF in
private theorem w229352 (v : Fin 3) : ∀ q ∈ k.w524751 a b c v,
    D p k.n N (q.1.map (w667447.map (v163401 i _))) (q.2.map (w667447.map (v163401 i _))) = 0 := by
  have hθ := hk.θ.le
  intro q hq
  simp only [w016332.w524751, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hF.w778808 _ _ _ _ _ subset_rfl
      (fun l _ hl => by simp only [v163401, w893692 a b (![a, b, c] v) hl]) hθ
  · exact hF.w778808 _ _ v122109 _ _ (Finset.subset_univ _)
      (fun l hl h4 => by simp only [v163401, w918890 a b (![a, b, c] v) hl h4]) (by linarith)
  · show D p k.n N (.atom (.t (v163401 i _ (w011396 a b (![a, b, c] v))) Finset.univ (k.θ + k.θ)))
      ((up v998482 (k.d v)).map (w667447.map (v163401 i _))) = 0
    rw [w895994, w878177 i _ (h.add i) v, show k.θ + k.θ = 2 * k.θ by ring]
    exact hF.w319780 v _
  · exact hF.free _ _ {6} _ _ (Finset.subset_univ _) (fun _ _ => rfl) (by linarith)

include h hk hF in
theorem w970817 : ∀ q ∈ k.w140197 F,
    D p k.n N (q.1.map (w667447.map (v163401 i _))) (q.2.map (w667447.map (v163401 i _))) = 0 :=
  w724803 F (fun f hf => w713632 h hk F hF i f hf) (fun v => w229352 h hk hF i v)

private theorem w568988 {x : ℕ} (hx : ¬ p ∣ x) (n : ℕ) : IsUnit (x : ZMod (p ^ n)) :=
  (ZMod.isUnit_iff_coprime x (p ^ n)).2
    (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)).symm

include h hF in
theorem w529687 (hb : ¬ p ∣ b i) (hc : ¬ p ∣ c i) : k.w353116 ≤
    D p k.n N ((k.v761359 a b).1.map (w667447.map (v163401 i _))) ((k.v761359 a b).2.map (w667447.map (v163401 i _))) := by
  show k.w353116 ≤ D p k.n N (.atom (.t (v163401 i _ (z₂ a b)) Finset.univ k.θ)) ((up v998482 k.k₂).map (w667447.map (v163401 i _)))
  rw [w895994, w967131]
  have hab : (a i : ZMod (p ^ k.n)) + b i = (c i : ℕ) := by rw [← h.add i]; push_cast; rfl
  exact hF.w962678 _ _ (w568988 hb k.n) (hab ▸ w568988 hc k.n)

end w357961.w560388
