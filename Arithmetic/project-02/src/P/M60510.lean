import P.M40050

namespace w439130.w902588.v581810

open scoped Classical

theorem w583317 : w879300 := by
  intro ad w942729 bu w093127 re L Ω F _ _ _ _ _ _ t ht hg C
  have w222759 := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨a2, -, ⟨r', e', s2, w399631, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) w399631
  choose S M hM hB _ using w942729 L Ω F t ht hg C
  have key : ∀ n ≥ (2 : ℤ), ∃ ψ : w267866 L t → ℝ, v114827 ψ ∧
      v463997 ψ = w108676 n * w180682 (C.ν 2) (C.X.R 2 0) - 13 * w180682 (C.ν n) (C.X.R n 0) ∧
      ∀ (b : w267866 L t) (S' : w753444 L) (M' : w289150 Ω F S'), w887255 C.X b.1 M' → S'.w252693 →
        ψ b = (13 * (n * (n - 1) / 2 : ℝ) - w108676 n) * M'.v333875 := by
    intro n hn
    obtain ⟨w464246, -, ⟨r, e, w669737, li, -⟩, -⟩ := bu L Ω F t ht hg C n hn
    obtain ⟨w687516, w807418, -⟩ := dl.basis (C.ν n) r e (w669737 ▸ w464246) li
    obtain ⟨τ, hτ⟩ := re L Ω F t ht hg C n hn r r' e e' ⟨li, w669737⟩ ⟨w399631, s2⟩
    choose φ hφ _ using fun b => hτ b (S b) (M b) (hM b) (hB b)
    obtain ⟨un, w233073, w470490⟩ := w093127 L Ω t ht τ φ hφ
    have sc : ∀ (c : ℝ) (χ : w267866 L t → ℝ), v114827 χ → v114827 (c • χ) := fun c χ h =>
      w222759.map₂ (fun x _ => c * x) χ χ (by simp) h h
    have w537118 : ∀ χ χ' : w267866 L t → ℝ, v114827 χ → v114827 χ' → v114827 (χ + χ') := fun χ χ' h h' =>
      w222759.map₂ (fun x y => x + y) χ χ' (by simp) h h'
    refine ⟨(fun b => (φ b : ℝ)) + ((-13 : ℝ) • (fun b => w553964 (w907786 Ω (C.ν n b) e)) +
      (w108676 n : ℝ) • fun b => w553964 (w907786 Ω (C.ν 2 b) e')), w537118 _ _ w233073 (w537118 _ _ (sc _ _ w687516) (sc _ _ v2)), ?_, ?_⟩
    · rw [w222759.w327158.add _ _ w233073 (w537118 _ _ (sc _ _ w687516) (sc _ _ v2)), w222759.w327158.add _ _ (sc _ _ w687516) (sc _ _ v2),
        w222759.w327158.smul _ _ w687516, w222759.w327158.smul _ _ v2, w470490, ← w807418, ← d2, w669737, s2]
      ring
    · intro b S' M' h h'
      obtain ⟨ρ, h1, h2⟩ := hτ b S' M' h h'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← un b ρ h1, h2]
      ring
  obtain ⟨ψ, w624511, -, h3⟩ := key 3 (by norm_num)
  have tot : ∀ (b : w267866 L t) (S' : w753444 L) (M' : w289150 Ω F S'), w887255 C.X b.1 M' → S'.w252693 →
      M'.v333875 = ψ b / 2 := fun b S' M' h h' => by
    rw [h3 b S' M' h h']
    norm_num [w108676]
  have del : ∀ b : w267866 L t, delta L C.X b.1 = ψ b / 2 := fun b => by
    have : {s | ∃ (S : w753444 L) (M : w289150 Ω F S), w887255 C.X b.1 M ∧ S.w252693 ∧ s = M.v333875} = {ψ b / 2} := by
      ext s
      refine ⟨fun ⟨S', M', h, h', hs⟩ => hs.trans (tot b S' M' h h'), fun hs => ⟨S b, M b, hM b, hB b, ?_⟩⟩
      rw [tot b _ _ (hM b) (hB b)]
      exact hs
    rw [delta, this, csInf_singleton]
  have sd : v114827 fun b : w267866 L t => delta L C.X b.1 := by
    simpa only [del] using w222759.map₂ (fun x _ => x / 2) ψ ψ (by simp) w624511 w624511
  refine ⟨sd, fun b S' M' h h' => (del b).trans (tot b S' M' h h').symm, fun n hn => ?_⟩
  obtain ⟨χ, -, m1, h1⟩ := key n hn
  have : χ = (13 * (n * (n - 1) / 2 : ℝ) - w108676 n) • fun b : w267866 L t => delta L C.X b.1 := by
    funext b
    rw [h1 b _ _ (hM b) (hB b), tot b _ _ (hM b) (hB b), Pi.smul_apply, del, smul_eq_mul]
  rw [this, w222759.w327158.smul _ _ sd] at m1
  simp only [v861911.w488808, v861911.la, v861911.v426578, w108676] at m1 ⊢
  push_cast at m1
  linear_combination m1 / 13

end w439130.w902588.v581810
