import P.M63646
import P.M99357

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091.v747052
open Matrix Module w581521.L w581521.w063846
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {α : w892880 D'.n D.n ℚ} {U : w508236 D.n}

theorem w777832 {G : w508236 E.n} (g : w265480 e U α G) {x : w295602 D.n w691908} {x' : w295602 D'.n w691908} :
    v780494 e x x' ∈ w986635 G ↔ x ∈ w986635 U ∧ x' = w693447 α *ᵥ x := by
  have k : ∀ φ : w691908 →ₗ[ℚ] ℚ, φ ∘ v780494 e x x' ∈ G ↔ φ ∘ x ∈ U ∧ φ ∘ x' = φ ∘ (w693447 α *ᵥ x) := fun φ => by
    rw [w853860, g, w610057]
    exact ⟨fun ⟨_, a, b⟩ => by rw [(w479460.1 b).1, (w479460.1 b).2]; exact ⟨a, rfl⟩, fun ⟨a, b⟩ => ⟨_, a, by rw [b]⟩⟩
  exact ⟨fun h => ⟨fun φ => ((k φ).1 (h φ)).1, v709014 fun φ => ((k φ).1 (h φ)).2⟩, fun h φ => (k φ).2 ⟨h.1 φ, by rw [h.2]⟩⟩

theorem v076777 (m0 : v132643) (w130284 : w825489) (hx : w244553) (w159225 : w628073) : w293095 := by
  rintro D D' T T' σ U α y y' u y₁ w206125 v ⟨E, e, P, h, i, co⟩ r m m'
  obtain ⟨g1, g2, w731638⟩ := w159225 D D' E e h
  obtain ⟨G, g⟩ := g1 U α
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨v', w', -⟩ := (m0 D' T' σ y₁ w206125 v m').1
  have mp := (i σ _ _ fun N => w283160 e (u N) (v N)).2 ⟨y, y', u, y₁, w206125, v, m, m', rfl, rfl, fun _ _ => w608540⟩
  obtain ⟨G', t, c, f, -, k⟩ := w130284 E P σ _ _ _ G co mp (((w731638 U α G g).2.2 y y₁).2 r)
  rw [w304861 (P.wf _ _ _ _ mp).2.2.2.1, w462775] at c
  have c' := (v037707 (g' := w283160 e (v080706 u') (v080706 v')) (by rw [w832040, w.i, w'.i, w391132]) c f.le).1
  obtain ⟨U', β, g'⟩ := g2 G' fun x a => by
    have := c' _ (w690374.2 a)
    rw [show w342685 (v780494 e 0 x) = v780494 e (w342685 0) (w342685 x) from w853860 (algebraMap ℚ w691908), w560952, map_zero, mulVec_zero, w777832 g,
      mulVec_zero] at this
    exact w897329 (by rw [← w'.w136914 (w342685 x), this.2, mulVec_zero, map_zero])
  have s : ∀ z ∈ w986635 U, v080706 u *ᵥ z ∈ w986635 U' ∧ v080706 v *ᵥ w693447 α *ᵥ z = w693447 β *ᵥ v080706 u *ᵥ z := fun z a => by
    rw [← w777832 g', ← w560952]; exact c _ ((w777832 g).2 ⟨a, rfl⟩)
  refine ⟨U', β, ((w731638 U' β G' g').2.2 _ _).1 t, (w304861 w.c).2 fun z a => (s z a).1,
    (w731638 U' β G' g').1.symm.trans (f.trans (w731638 U α G g).1), (w665648 w.c w'.c).2 fun z a => (s z a).2, fun N p x a => ?_⟩
  obtain ⟨z₀, b₀, w₁, n, q₀⟩ := k (v780494 e x (y₁ + w343542 α *ᵥ (x - y))) ⟨(h.2.1 _ _).2 ⟨a.1, hx D D' U α y y₁ r x a⟩, by
    rw [w131333, add_sub_cancel_left]; exact ((w731638 U α G g).2.1 _ _).2 ⟨a.2, rfl⟩⟩
  obtain ⟨γ, l, o, q⟩ := q₀ N p
  obtain ⟨z, b, rfl⟩ := o.symm.subset b₀
  obtain ⟨x', x₁, rfl⟩ := w738141 e z
  have n' := ((m0 E P σ _ _ _ n).2.2.1 _ (inv_mem l)).1
  have q' := w587449 (w608540 (A := γ⁻¹.1)) q
  rw [← mul_assoc, γ.inv_mul, one_mul] at q'
  rw [← v286093.w963817, inv_mul_cancel, v286093.v834731] at n'
  have b' := b.2
  rw [w131333, (w731638 U' β G' g').2.1] at b'
  refine ⟨x', ⟨((h.2.1 _ _).1 b.1).1, b'.1⟩, ?_⟩
  rw [← b'.2, add_sub_cancel]
  exact w178668 (w := fun N => w283160 e (u N) (v N)) i p w608540 ⟨_, n', q'⟩

end w581521.w234091.v747052
