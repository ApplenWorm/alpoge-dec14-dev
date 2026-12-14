import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w531893 : w756211 := by
  intro hC hK w436837 hF hS w512847 w965514 L Ω F _ _ _ _ _ _ b S V hb hV f β hf hβ a ha h1
  have ch := w436837 L Ω F b S V hb hV f hf
  have := hb.v951725
  have w575353 := fun i => (hV.w978195 (h1 i).le).1 (h1 i)
  have a0 : a ≠ 0 := fun h => by simpa [h] using h1 β.1
  have fin : {γ : S.w931005 | V.w799124 f γ ∧ V.ev γ a = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hC.w907986 L (S.K i) _ (w575353 i)).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h2, h3⟩
    exact Set.mem_iUnion.2 ⟨i, P, fun h => (P.v385516 hC (w575353 i) (ch.reg a ha _ h2)).2 h h3, rfl⟩
  obtain ⟨g, hg, sep⟩ := hS L Ω F b S V hb hV f (insert β fin.toFinset) hf fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    exacts [hβ, (fin.mem_toFinset.1 hγ).1]
  obtain ⟨n, hn⟩ := w965514 L Ω F b S V hb hV f hf g hg
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset
    (fin.toFinset.image fun γ => (V.ev γ (f ^ n) - V.ev β (f ^ n)) / (V.ev β g - V.ev γ g))
  obtain ⟨hf', p1, p2⟩ := hn ν
  obtain ⟨R, hR⟩ := ch.ring
  have cm := ch.const _ (hb.v159485 ν)
  have m1 : f ^ n ∈ V.A Ω f := hR.le (R.pow_mem (hR.ge ch.self) n)
  have w066881 : w220534 Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge cm) (hR.ge hg))
  have w733344 : ∀ γ, V.w799124 f γ → V.ev γ a = 0 → V.ev γ (f ^ n + w220534 Ω ν * g) = V.ev β (f ^ n + w220534 Ω ν * g) →
      V.w993481 Ω f β γ := fun γ h2 h3 h4 => by
    have hγ := fin.mem_toFinset.2 ⟨h2, h3⟩
    refine sep β (Finset.mem_insert_self _ _) γ (Finset.mem_insert_of_mem hγ) (by_contra fun h5 => hν ?_)
    rw [ch.w265443 _ h2 _ m1 _ w066881, ch.w265443 _ hβ _ m1 _ w066881, ch.w254328 _ h2 _ cm _ hg, ch.w254328 _ hβ _ cm _ hg,
      ch.w046667 γ _ ν (by simp), ch.w046667 β _ ν (by simp)] at h4
    exact Finset.mem_image.2 ⟨γ, hγ, by rw [div_eq_iff (sub_ne_zero.2 h5)]; linear_combination h4⟩
  have w894543 : f ^ n + w220534 Ω ν * g ∈ V.A Ω f := hR.le (R.add_mem (hR.ge m1) (hR.ge w066881))
  generalize f ^ n + w220534 Ω ν * g = f' at *
  have eA : V.A Ω f' = V.A Ω f := by simp only [w815563.A, p1]
  refine (w406894 (fun x hx => ⟨fun h => ⟨(p1 x).2 h.2.1, h.2.2 f' w894543⟩, fun h => ?_⟩)
    fun _ _ _ => rfl).trans ((hF L Ω F b S V hb hV f' a (V.ev β f') hf' h1).trans (w406894
      (fun γ hγ => ⟨fun h => ?_, fun h => ⟨(p2 γ).2 h.2.1, (h.2.2 f' w894543).symm⟩⟩) fun _ _ _ => rfl))
  · obtain ⟨γ, hγ⟩ := (w512847 L Ω F b S V hb hV f' hf').1 x h.1 (hb.w105734 h.2)
    have c1 : V.w056596 b f γ x := ⟨(p2 γ).1 hγ.1, (p1 x).1 h.1, eA ▸ hγ.2.2⟩
    have h2 : x.val a = 0 := by_contra fun h2 => (or_self_iff.1 hx) ((x.v385516 hC a0 (ha.1 x c1.2.1)).1 h2)
    exact (ch.w844588 γ β x c1).2 (w399714 (w733344 γ c1.1 (hb.w517104 (c1.2.2 a ha) (by simp [h2]))
      (hb.w517104 (c1.2.2 f' w894543) h.2)))
  · have h2 := (p2 γ).1 h.1
    exact w733344 γ h2 (by_contra fun h3 => (or_self_iff.1 hγ) ((γ.2.v385516 hC (w575353 _) (ch.reg a ha _ h2)).1 h3)) h.2

end w439130.w902588.w984841
