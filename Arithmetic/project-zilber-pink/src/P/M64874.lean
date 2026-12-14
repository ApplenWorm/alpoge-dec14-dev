import P.M94474
import P.M89826
import P.M42012

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.w987496
open w397618 (w534253 w057085 Is w340002)
variable {T : w534253} {D : w063846}

theorem w320139 (m : T.w558391) {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ w340002) (f : T.R) : T.ev x f ∈ w340002 := by
  have hA : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ w340002 := fun a ha =>
    m.w349825 (S := w340002.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x (algebraMap w340002 T.R c) ∈ w340002 from by rw [AlgHom.commutes]; exact c.2) h ha
  let φ : m.A ⊤ ⊤ →+* w340002 := ((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict w340002 fun a => hA a a.2
  have i : IsIntegral w340002 (T.ev x f) := (m.w159352 f).map_of_comp_eq φ (T.ev x : T.R →+* ℂ) (by ext; rfl)
  have : Algebra.IsIntegral ℚ w340002 := Algebra.IsAlgebraic.isIntegral
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ i)

theorem v888293 (w109143 : w810138.F.w410957) (w059456 : F.w406020) (w858088 : F.w600746) {o : w057085 T D} {C : D.v410370} {M : ℕ} {m : T.w558391} (p : 0 < M) (d : 3 ∣ M)
    (hm : Is o 1 C M m) (x : T.X) (h : D.w296332 (o.pr x)) : w851393 x := by
  obtain ⟨a, e, hz, -⟩ := hm.w644741
  obtain ⟨s, hs⟩ := hz x
  obtain ⟨I, hI, -⟩ := m.w729444 x
  have h0 : T.ev x (m.z (I 0)) ≠ 0 := by rw [map_mul] at hI; exact left_ne_zero_of_mul hI
  have t : w933418.v159054 (D := D) (D' := D) 1 (o.pr x) = o.pr x := by simp [w933418.v159054]
  rw [t] at hs
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u.1 = (T.ev x (m.z (I 0)))⁻¹ := ⟨.mk0 _ (inv_ne_zero h0), rfl⟩
  have hq : ∀ i, T.ev (u • x) (m.z i) ∈ w340002 := fun i => by
    have : T.ev (u • x) (m.z i) = ∏ j, (C.θ M (o.pr x) (e i j) / C.θ M (o.pr x) (e (I 0) j)) := by
      rw [show T.ev (u • x) (m.z i) = u.1 ^ 1 * T.ev x (m.z i) from m.w617143 i u x, Finset.prod_div_distrib, hu, hs, hs]
      rw [hs] at h0
      have := left_ne_zero_of_mul h0
      have := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact prod_mem fun j _ => w234091.v747052.w183156 w109143 w059456 w858088 C p d h _ _
  rintro a c ⟨j, f, -, g, -, hf, hg, n, -, k⟩
  have : c = T.ev (u • x) f / T.ev (u • x) g := by
    rw [show T.ev (u • x) f = u.1 ^ j * T.ev x f from hf u x, show T.ev (u • x) g = u.1 ^ j * T.ev x g from hg u x, ← k]
    have := u.ne_zero
    field_simp
  rw [this]
  exact mem_algebraicClosure_iff.1 (div_mem (w320139 m hq f) (w320139 m hq g))

end w581521.w704916.w987496
