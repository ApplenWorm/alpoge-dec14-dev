import P.M19799
import P.M58596
import P.M57893
import P.M32929
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
theorem w658816 (base : w006228) (alg : w655437) (w548667 : v286093) (lv : F.w249175) (w331580 : F.w410663) (w485162 : F.w814132) (w883369 : w234091.w792789) : w856916 := by
  intro D M K _ _ M0 w597550 W hW b a ha
  have w042049 : 0 < 3 * M := by omega
  have w269440 := dvd_mul_right 3 M
  obtain ⟨r, θ, 𝒯, hb⟩ := base D (3 * M) w042049 w269440
  obtain ⟨⟨U₀, c1, c2, w915672⟩, -⟩ := w883369 D
  obtain rfl : U₀ = ⊤ := by
    rw [show D.w481399 U₀ = ⊥ from (Submodule.eq_bot_iff _).2 fun a h => w597550 a ((c2 a).1 h)] at c1
    exact eq_top_of_isCompl_bot c1
  have t0 := (w915672 _ (mem_connectedComponentIn D.mem)).1
  have A := fun U y h => (alg D _ _ θ 𝒯 w042049 w269440 hb U y h).1
  have X := A ⊤ _ t0.1
  obtain ⟨B, h, U, -, w583709, ⟨y, w223984, y2⟩, w810668, -, w355749, w331617⟩ := w548667 D _ _ θ 𝒯 w042049 w269440 hb _ X
  obtain ⟨_, -, z, w617143, -⟩ := w810668 y w223984 y2
  obtain ⟨t1, t2⟩ := w355749 z w617143
  have sub := (X.2.2 _ _ ⟨{h}, Set.singleton_subset_iff.2 w583709, rfl⟩ (A U z t1.1).1 fun x hx => by
    by_cases e : h x = 0
    · obtain ⟨T, -, f⟩ := X.1
      exact Or.inl ⟨(f.le hx).1, by rintro _ rfl; exact e⟩
    · obtain ⟨γ, g, x', p, q⟩ := w810668 x hx e
      exact Or.inr ⟨γ, g, x', t2 p, q⟩).resolve_left fun s => y2 ((s w223984).2 h rfl)
  obtain ⟨γ, g1, g2⟩ := (w331580 D U z t1.1).2 (3 * M) ⊤ _ t0.1 fun x hx => sub ⟨1, one_mem _, x, hx, by
    rw [show v089970 1 x = w656176 ℝ 1 *ᵥ x from rfl, w533388, one_mulVec]⟩
  have top := ((w485162 D ⊤ _).2 t0).2.2 U z t1.1 fun x hx => by
    obtain ⟨x', p, q⟩ := g2 (show v089970 γ x ∈ D.v460018 ⊤ D.y₀ from ⟨(((lv D _).1 γ).1 g1).1.2.le ⟨x, hx.1, rfl⟩, w889875⟩)
    have q : w656176 ℝ γ⁻¹ *ᵥ w656176 ℝ γ *ᵥ x' = w656176 ℝ γ⁻¹ *ᵥ w656176 ℝ γ *ᵥ x := congrArg (w656176 ℝ γ⁻¹ *ᵥ ·) q
    rw [mulVec_mulVec, mulVec_mulVec, (w619373 γ).2, one_mulVec, one_mulVec] at q
    rwa [← q]
  rw [ad, sum_mulVec]
  refine sum_mem fun i _ => ?_
  obtain ⟨m, c, β, p, e⟩ := w331617 (Pi.single i 1) (top trivial)
  have : (D.L.c i).map (Int.cast : ℤ → K) = ∑ j, (c j : K) • ((β j).1.map (Int.cast : ℤ → K) - 1) := by
    ext s t
    rw [show ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) by simp [ad, Pi.single_apply]] at e
    have := congrArg (fun A : w427199 D.n ℚ => (A s t : K)) e
    by_cases f : s = t <;> simpa [Matrix.sum_apply, f] using this
  rw [smul_mulVec, this, sum_mulVec]
  refine W.smul_mem _ (sum_mem fun j _ => ?_)
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  obtain ⟨w087246, w105579⟩ := ((lv D _).1 _).1 (p j).1
  exact W.smul_mem _ (sub_mem (hW _ (((lv D M).1 _).2 ⟨w087246, fun s t => (Int.natCast_dvd_natCast.2 (dvd_mul_left M 3)).trans (w105579 s t)⟩) a ha) ha)

end w581521.w476069.v011509
