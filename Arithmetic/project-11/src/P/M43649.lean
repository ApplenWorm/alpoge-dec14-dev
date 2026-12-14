import P.M66795

noncomputable section

namespace w403962.w300987
open w357961 w439130
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

private theorem w092388 {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : w439130.w667447 ι V, a.v364617 k → a.v364617 k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, w399353, h0, hγ⟩ => ⟨hω, w399353, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem w121831 {α : Type} (x y : w689164 α) : w756867 (x ⊓ y) = w756867 x + w756867 y := rfl

private theorem w461949 {α : Type} (x₀ : w689164 α) (l : List (w689164 α)) :
    w756867 (w689164.v350108 x₀ l) = (l.map w756867).sum + w756867 x₀ := by
  induction l with
  | nil => simp [w689164.v350108]
  | cons y l ih =>
    change w756867 y + w756867 (w689164.v350108 x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem w387378 {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem w303583 : w750403 := by
  intro T hT k' hk r hr
  have w942730 : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : w756867 (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have w753760 : (r.K T.o).v783589 (w667447.v364617 T.k) := hK.mono fun _ ha => ha.1
  rw [v922959.K, w689164.w103885] at w753760
  obtain ⟨⟨-, -, w528902, hγ⟩, w309070⟩ := w753760
  have w455764 := hsize
  rw [v922959.K, w461949] at w455764
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (w092388 hk), hK.mono fun a ha => w092388 hk a ha.1, hsize, w528902,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ w689164.atom (w667447.t T.o {f.ϖ} (f.g + r.θ))).map w756867)
      (by simp [w560388.w779380.w548518])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : w439130.w793557 T.ι T.V =>
      f.P ⊓ w689164.atom (w667447.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, w675033⟩ := w309070 _ hmem
    have w001254 := List.le_sum_of_mem (List.mem_map_of_mem (f := w756867) hmem)
    rw [w121831] at w001254
    exact ⟨(hg f hf).2, by linarith, hP.mono (w092388 hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans w942730⟩⟩

theorem w090815 : w495051 := by
  intro hW w201916 w920747 hR hQ T s m h
  have w264725 : ∀ x ∈ w380405 T s, x.v783589 (w226221.v732368 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (w124215 T s true r.S).v783589 (w226221.v732368 T m) :=
      (w920747 T s m h r.z r.T r.θ (h.w049450.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (w201916 T s m h _ (h.w049450.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (w201916 T s m h _ ((hR T h.w049450 r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.w049450 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (w920747 T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have w974735 : ∀ b x, w756867 (w124215 T s b x) ≤ c * w756867 x := hW T s m h
  have w219546 : ∀ b a, w756867 (w124215 T s b (.atom a)) ≤ c := fun b a => by
    simpa [w756867] using w974735 b (.atom a)
  have w446516 : ((w380405 T s).map w756867).sum ≤ 35 * m ^ 3 := calc
    ((w380405 T s).map w756867).sum ≤ (T.rules.map fun r => c * 3 * w756867 (r.K T.o)).sum := by
      rw [w380405, w387378]
      refine List.sum_le_sum fun r hr => ?_
      have hS : w756867 (w124215 T s true r.S) ≤ c := w219546 true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, w121831, w387378]
      calc _ ≤ c + (c + c * w756867 (r.K T.o) + (r.pl.map
          fun f => 2 * c * (w756867 f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (w974735 _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, w121831, w121831]
            have := w974735 false f.P
            have := w219546 true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (w560388.w779380.w548518 f.P)
            linarith
        _ = c * 3 * w756867 (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.w049450 r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => w756867 (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.w049450.size.trans h.w470813)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨w264725 x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans w446516⟩,
    w446516, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ w380405 T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end w403962.w300987
