import P.M07759
import P.M36061
import P.M43306
import P.M19929
import P.M19286

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix w810138
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w378714 (F : w196953) (w924829 : w311857) (w485162 : w814132) (w057762 : w580425.w299075) (ms : w357124) (w393090 : w645496.w434455) (w001567 : w383857) (w222901 : w299695.w568835) (w811750 : w128378) :
    w137806 := by
  rintro g r M Y R₀ hR hg hr - hY
  obtain ⟨c, c1, c0, red⟩ := w057762 g R₀ hR hg
  have w971503 := hR.E 1
  have g2 := w056784.R.w502888 hR hg hg
  have r2 := w056784.R.w502888 hR hr hr
  have w617143 := w056784.R.w888683 (w971503.E 1) (w056784.R.w502888 w971503 g2 r2)
  have w020316 := w056784.R.w888683 w971503 g2
  have w209388 := w056784.R.w246701 w971503 (w056784.R.w502888 hR hg hr)
  obtain ⟨e₁, b₁, ms⟩ := ms _ _ c c0 _ w971503 g2 r2 c1
  obtain ⟨e₂, b₂, w393090⟩ := w393090 _ c c0 _ w971503 g2 c1
  obtain ⟨e₃, b₃, w001567⟩ := w001567 _ _ w971503 g2
  obtain ⟨e₄, b₄, w811750⟩ := w811750 _ _ ((w971503.E 1).E 1) w617143
  obtain ⟨C, w758661, w222901⟩ : ∃ C : ℕ, C ≤ w299695.E 12 (w299695.E 1 R₀) ∧ w299695.w509102 (g + g) c C := ⟨_, le_rfl, w222901 _ c _ w971503 g2 c0 c1⟩
  simp only [w299695.w579519] at w617143 w020316 w209388 b₁ b₂ b₃ b₄ w758661
  obtain ⟨X, hX⟩ : ∃ X, X = (Y + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((X + 2) ^ e₂ + 2) ^ e₃ := ⟨_, rfl⟩
  refine ⟨_, ?_, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ _ hb cl a ha s1 s2 => w687343 F w924829 w485162 (Y := Y) (X := X) (X₁ := W + C * W ^ 2)
    (X₃ := (Fintype.card (w613553 (g + g) × w613553 (g + g)) * ((W + C * W ^ 2) * X) + (W + C * W ^ 2) * X + 2) ^ e₄) red
    (fun 𝔥 T x y z => ?_) (fun 𝔥 𝔫 τ w293067 w902915 w109547 le nz sp => ?_) (fun ι A h x hx => ?_) M G ρ π 𝒯 𝔲 b κ N t D u hκ hb cl a ha s1
    (w370956 s2)⟩
  · refine w299695.up (w299695.v791119 (k := 14) hR ?_)
    rw [w236842, hW, hX]
    generalize Fintype.card (w613553 ((g + g) + (r + r)) × w613553 ((g + g) + (r + r))) = y₁, Fintype.card (w613553 (g + g) × w613553 (g + g)) = y₂,
      Fintype.card (w613553 (g + r)) = y₃ at w617143 w020316 w209388 ⊢
    repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow) | (apply w299695.Le.v458496; decide)
  · obtain ⟨h, l, p, q, -⟩ := ms 𝔥 T Y x y z
    exact ⟨h, fun k i j => by rw [hX]; exact_mod_cast (p k i j).1, q⟩
  · obtain ⟨N₀, d0, n0⟩ := (w393090 𝔥 τ w902915).2 X (Nat.cast_nonneg _) fun x hx => Submodule.span_mono (fun _ h => And.intro h.1
      (h.2.imp fun _ h => And.intro h.2.symm fun i j => by exact_mod_cast h.1 i j)) (sp hx)
    obtain ⟨N', n1, d1⟩ := w001567 𝔥 𝔫 τ N₀ w902915 w109547.1 le nz ((w485162 _ 𝔫 τ).2 w109547).2.1 d0
    obtain ⟨v, vb, pj⟩ := w222901 𝔫 τ N' w293067 w109547.1 d1
    have : N' ≤ W := hW ▸ n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by exact_mod_cast n0) 2) _)
    refine ⟨N', v, ⟨d1.1, pj⟩, this.trans (Nat.le_add_right _ _), fun p q => ?_⟩
    have y : |v p q| ≤ (C * N' ^ 2 : ℕ) := by exact_mod_cast vb p q
    exact y.trans (Int.ofNat_le.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)).trans (Nat.le_add_left _ _)))
  · refine Submodule.span_mono ?_ ((w811750 ι _ A 0 fun i => ⟨Int.natCast_nonneg _, h i⟩).1 x hx)
    rintro _ ⟨z, p, q⟩
    exact ⟨z, fun k => by exact_mod_cast p k, q⟩
end w228282.w642562.G
