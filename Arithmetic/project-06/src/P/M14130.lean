module

public import P.M77116

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open W (F)
noncomputable section

def w107230.v121055 [V : Val] (f : w107230) (φ : w574571 → F → F) : w107230 :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma w107230.w606434 [V : Val] (f : w107230) (φ : w574571 → F → F) (v : w574571 → F) :
    (f.v121055 φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma w107230.v768555 {V V' : Val} (h : V.Le V') (f : @w107230 V) :
    ∃ (f' : @w107230 V') (r : @w574571 V' → @w574571 V), ∀ v, @w107230.ev V' f' (fun t => v (r t)) = @w107230.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, w329077, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [w107230.ev, Sum.elim_inl, Sum.elim_inr, w329077, hφ, e.injective.extend_apply]

lemma Val.w247702 (V : Val) : Val.v509967.Le V := fun t => t.elim

end
end w357961.v810778
