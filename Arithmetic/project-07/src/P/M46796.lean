import P.M08194

namespace w439130.E.w541061.w727035
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

theorem w015992 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (w015992 l x hx).trans (Nat.le_add_left _ _)

theorem v796463 {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (v796463 c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem w490251 {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (w490251 g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem w985863 : w109802 := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have w804031 : ∀ r ∈ T.rules, (up T s true r.S).v783589 (w588642.v364617 T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have w297358 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).v783589 (w588642.v364617 T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have w379963 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).v783589 (w588642.v364617 T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have w603377 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).v783589 (w588642.v364617 T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have w264725 : ∀ x ∈ w395860 T s, x.v783589 (w588642.v364617 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact w804031 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w804031 r hr, w297358 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w804031 r hr, w379963 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w804031 r hr, w603377 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have w974735 : ∀ (b : Bool) x, w756867 (up T s b x) ≤ c * w756867 x := fun b x => hW T s m h b x
  have w693142 : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          w756867).sum ≤ c * (3 * w756867 (r.K T.o)) := by
    intro r hr
    have hS1 : w756867 (up T s true r.S) ≤ c := by simpa [v922959.S, w756867] using w974735 true r.S
    have hK := w974735 false (r.K T.o)
    have w618899 : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          w756867).sum ≤ (r.pl.map fun f => c * (w756867 f.P + 1 + 1 + 1)).sum := by
      refine w490251 _ _ _ r.pl fun f _ => ?_
      have h1 := w974735 false f.P
      have h2 : w756867 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [w756867] using w974735 true (.atom (.t r.z {f.ϖ} r.θ))
      show w756867 (up T s true r.S) + w756867 (up T s false f.P) +
        (w756867 (up T s true r.S) + w756867 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have w240261 := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => w756867 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (w756867 f.P + 1)).sum :=
      v796463 _ _ r.pl fun f _ => by
        have := w357961.w560388.w779380.w548518 f.P
        omega
    rw [List.sum_map_mul_left] at w618899 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * w756867 (r.K T.o) = c + c * (r.pl.map fun f => w756867 f.P + 1).sum := by rw [w240261]; ring
    have e0 : w756867 (up T s true r.S ⊓ up T s false (r.K T.o)) =
        w756867 (up T s true r.S) + w756867 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have w446516 : ((w395860 T s).map w756867).sum ≤ 35 * m ^ 3 := by
    have h1 := w490251 _ w756867 (fun r => c * (3 * w756867 (r.K T.o))) T.rules w693142
    have h2 : (T.rules.map fun r => c * (3 * w756867 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => w756867 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((w395860 T s).map w756867).sum ≤ c * 3 * (T.rules.map fun r => w756867 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨w264725 x hx, (w015992 _ _ (List.mem_map_of_mem hx)).trans w446516⟩, w446516, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ w395860 T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end w439130.E.w541061.w727035
