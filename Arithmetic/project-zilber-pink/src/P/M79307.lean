import P.M39755

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w864864
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open Subring (inclusion closure)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : w427199 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : v921748 p} {H : w692049.w555103 s.N l}
open IsLocalRing
variable (A : W.w706838 H N) (P : W.w022746 N v)
include A P
theorem w002935 [Fact p.Prime] (w278648 : w877933) (cmp : w720146) (w453864 : w340091) (w841737 : w594407) (w511153 : w696546) (w499190 : w681056) {𝒢} (G : W.w369261 N 𝒢) (L : w143928 M)
    (c : M.Coprime p) (j) : ∃ (ι : Type) (_ : Finite ι) (R : ι → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.w704127 v M (R a)),
      (∀ a, j = (δ a).j) ∧ ∀ (ε : W.S j →+* v.V) y, W.w300491 y (w427383 v ε) → ∃ a x, (δ a).w588642 x y := by
  obtain ⟨S, r, le, -⟩ := w499190 D C s K W l H N A p v P M j ∅ L c (by simp)
  obtain ⟨ι, _, Q, _, μ, q, f⟩ := w204705 w278648 cmp w453864 w841737 w511153 (A.w368920 j).1 r.w368920 P.pr.1 v (fun _ _ φ => ∃ g, w704916.v463352 (W.P j) W.𝒬 φ g)
    (fun _ _ _ _ _ η ⟨_, h⟩ => ⟨_, v187437 h η⟩) fun k _ _ x => let ⟨a, _, φ, g, y, h, e⟩ := G.2.2 j k x; ⟨a.R, _, φ, y, h.w368920.1, ⟨g, h.w368920.2⟩, e⟩
  choose q g q' using q
  refine ⟨{a // ∃ (x : Q a →+* v.V) (y : _), W.w300491 y ((w427383 v x).comp (μ a))}, inferInstance, fun a => Q a, inferInstance,
    fun a => ⟨j, S, r, c, μ a, g a, q a, q' a, a.2⟩, fun _ => rfl, fun ε y h => ?_⟩
  have i : S ≤ W.w473227 (W.S j ⊔ w220534 W.F v.V.toSubring) := le.trans (sup_le (le_sup_left.trans w708049) (inf_le_right.trans (w768119 A.w112907)))
  have w161593 : W.S j ⊔ w220534 W.F v.V.toSubring ≤ W.w503246 y v.V.toSubring := sup_le (fun a m => (w529505 h.v509008).2 ⟨_, (ε ⟨a, m⟩).2, h ⟨a, m⟩⟩)
    (w647731 fun c m => (w529505 h.v509008).2 ⟨_, m, A.w688498 h.v509008 c⟩)
  obtain ⟨ε', t⟩ := w051149 (S := S) v fun a m =>
    have e := w464624 h.v509008 ⟨a, A.w359164 h.v509008 h.le (w768119 (sup_le_sup_left (w658033 le_top) _) (i m))⟩
    ⟨_, e.int (fun s n => (w529505 h.v509008).1 (w161593 n)) (i m), e⟩
  obtain ⟨a, x, rfl⟩ := f ε'
  exact ⟨⟨a, x, y, t⟩, x, t⟩
omit A P in
theorem v175610 (w278648 : w877933) (cmp : w720146) (w453864 : w340091) (push : w805170) (w841737 : w594407) (w511153 : w696546) (pt : v441779) (w499190 : w681056) : w146940 := by
  refine fun D C s K W l H N A p _ v P => ⟨fun _ => w117812 A P, fun M j S h ε y R _ φ g x c t w368920 is e => ?_, fun 𝒢 G M L c => ?_⟩
  · obtain ⟨Q, _, η, η', ζ, g1, e1, rfl, rfl, q⟩ := push _ R _ ((w222108 A w278648 φ).2 w368920) p _ _ _ φ _ _ x ε P.pr.1 h.w368920 inferInstance (w786214 v)
      (fun a m => by simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem m : -a ∈ maximalIdeal _)) e
    exact ⟨Q, _, ⟨j, S, h, c, η', _, e1 ▸ g1, e1 ▸ v187437 is η, ζ, y, t⟩, η, ζ, rfl, rfl, rfl, DFunLike.congr_fun e1, rfl, t, q⟩
  choose ι _ R _ δ e h using w002935 A P w278648 cmp w453864 w841737 w511153 w499190 G L c
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun a => R _ (f.symm a).2, inferInstance, fun a => δ _ (f.symm a).2, fun y i => ?_, fun j k _ _ ξ z => ?_⟩
  · obtain ⟨j, ε, t⟩ := w117812 A P i
    obtain ⟨a, q⟩ := h j ε y t
    exact (f.symm.surjective.exists (p := fun a => ∃ x, (δ _ a.2).w588642 x y)).1 ⟨⟨j, a⟩, q⟩
  choose φ w368920 e1 e2 using fun a => v054334 A w278648 (δ j a) (e j a)
  obtain ⟨E, hE⟩ := (w511153 _ _ _ φ w368920).2 (((maximalIdeal v.V).comap (w806917 A v.V)).map (w818866 A j)) fun 𝔪 m le => by
    obtain ⟨ε, y, t, rfl⟩ := v040221 A P w278648 w841737 pt 𝔪 (Ideal.map_le_iff_le_comap.1 le)
    obtain ⟨a, x, q⟩ := h j ε y t
    exact ⟨a, _, RingHom.ker_isPrime ((residue v.V).comp x), by rw [RingHom.comap_ker, w706949 t (e2 a x y q), RingHom.comp_assoc]⟩
  obtain ⟨a, -, x, rfl⟩ := hE k ξ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ξ)).2 fun a m =>
    z _ a rfl ((v.V.valuation_lt_one_iff _).1 m))
  exact (f.symm.surjective.exists (p := fun c => ∃ (e : j = (δ _ c.2).j) (x' : R _ c.2 →+* k),
    ∀ b, x.comp (φ a) b = x' ((δ _ c.2).φ ⟨b.1, e ▸ b.2⟩))).1 ⟨⟨j, a⟩, e j a, x, fun b => congrArg x (e1 a b)⟩
end w581521.w167885.w864864
