import P.M28045

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix MvPolynomial w056784
open w299695 (w524132 E w981314 w042895 Le v791119 w938564 w633640 w848451 w579519)
open w810138.w250134 (w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem v113546 (G : w486896) (l : w326116) (k : w582045) (b : w920562) (bl' : w384032) (al : w585717) {j M M' v D : ℕ} (L : w779333 g M) (L' : w779333 g M')
    (w387013 : ∀ i ≤ j, w779333 (g * i) M') {ι : w247873 g r M → w247873 g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {V : Set (w300491 (g + r))}
    {𝔩 : Lie (g + r)} {τ₀} (n : w496948 𝔩 τ₀) (hV : V ⊆ w059429 (w457624 g r M) (v460018 𝔩 τ₀)) (K : Subfield ℂ) [Countable K]
    {y : w300491 (g + r) → Fin v → ℂ} {ok : w300491 (g + r) → Prop} (w716020 : ∀ φ, v499387 D φ → (∃ u, φ u ≠ 0) → ∃ W, w734571 M W ∧ W ⊆ V ∧
      w309973 M W < w309973 M V ∧ ∃ (Θ : MvPolynomial (w247873 g r M) ℂ) (e : ℕ), Θ.IsHomogeneous e ∧ (∃ T ∈ W, eval (co M T) Θ ≠ 0) ∧
        ∀ T, eval (co M T) Θ ≠ 0 → ok T ∧ φ (y T) ≠ 0) : ∀ m ≤ j, ∀ Φ : (Fin m × Fin v → ℂ) → ℂ, v499387 D Φ → (∃ u, Φ u ≠ 0) →
      ∃ p : Fin m → w300491 (g + r), (∀ i, p i ∈ V ∧ p i ∈ v460018 𝔩 τ₀ ∧ ok (p i)) ∧ Φ (fun x => y (p x.1) x.2) ≠ 0 ∧
        ∑ i, w457948 (𝔩 ⊓ v804134 (p i)) (p i) + m * (w293545 M V + 1) ≤ m * w457948 𝔩 τ₀ + v857391 K (co M' (w283160 m p)) := by
  obtain ⟨⟨𝒯, w097175⟩, -⟩ := b.w409611 g r M _ _ L.good
  obtain ⟨⟨w942810, w524794⟩, -⟩ := b.w409611 g r M' _ _ L'.good
  intro m
  induction m with
  | zero => exact fun _ Φ _ ⟨u, hu⟩ => ⟨Fin.elim0, fun i => i.elim0, (congrArg Φ (funext fun x => x.1.elim0)).trans_ne hu, by simp⟩
  | succ m ih =>
    rintro hm Φ hΦ ⟨u, hu⟩
    obtain ⟨p, p1, p2, w042049⟩ := ih (by omega) _ ((w221636 hΦ).1 _) ⟨_, (congrArg Φ (w122466 u)).trans_ne hu⟩
    obtain ⟨W, w247127, w187560, w850106, Θ, e, t1, ⟨T, t2, w823203⟩, w748634⟩ := w716020 _ ((w221636 hΦ).2 _) ⟨_, p2⟩
    obtain ⟨π, hπ⟩ := (bl' g r m M').1
    have ms := (hπ p fun i => (p1 i).2.1.1).1
    have := C.w921498 K (co M' (w283160 m p))
    have w067778 := w842100 (K := w397363 K (co M' (w283160 m p))) (Set.countable_range fun d => Θ.coeff d)
    obtain ⟨q', w087246, w105579⟩ := (G.f.w508321 _ _ _ _ _ w097175).1 W _ w247127 (Set.countable_coe_iff.1 w067778)
    obtain ⟨γ, hγ, q, hq, rfl⟩ := hV (w187560 w087246)
    have pr := (((b.w860498 g r M _ _ L.good).mem γ).1 hγ).2 q hq.1
    rw [w706215 _ pr] at w105579
    have w358612 := (w228282.v542856.w418514 w247127.1 hq.1 (w228282.v542856.w042137 w247127.1 w087246) pr).1 w087246
    obtain ⟨w802905, w538570⟩ := w748634 q fun z => w823203 ((w105579 t2).2 _ ⟨e, Θ, t1, fun d => w495455 ⟨d, rfl⟩, rfl⟩ z)
    obtain ⟨-, g2, w731638⟩ := L.gen r (v207062 (w397363 K (co M' (w283160 m p))) (Set.range fun d => Θ.coeff d)) inferInstance q hq.1
    have r1 := w731638 W w358612 w105579
    have r2 : w293545 M W ≤ _ := ((G.f.w398042 _ _ _ (G.f.w602140 _ _ _ _ _ w097175).1).2.2.2.1 _ _ w105579).trans (g2.le.trans
      ((((k.hRK _ _ _ _ _ (w097175.ne q hq.1) (w097175.ne q hq.1)).2.2.2 _ w473697).1).trans
      (w604793 k.hRK (w524794.ne q hq.1) (w097175.ne q hq.1) fun c c' => w119619 (by rw [hι, hι]; exact w589352 _ _ _ _))))
    have w080042 := al.2 _ _ g r M' K (w387013 m (by omega)) L' _ ms q hq.1
    have w773159 := w238639 l L n hV hq
    refine ⟨Fin.snoc p q, fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ⟨w187560 w358612, hq, w802905⟩
      | cast i => rw [Fin.snoc_castSucc]; exact p1 i
    · rw [← w122466 fun x => _]
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using w538570
    · have : w283160 (m + 1) (Fin.snoc p q) = w228578 (w283160 m p) q := by rw [w283160, Fin.init_snoc, Fin.snoc_last]
      have w126696 : v857391 K (co M' (w283160 m p)) + v857391 (w397363 K (co M' (w283160 m p))) (co M' q) ≤ v857391 K (co M' (w283160 (m + 1) (Fin.snoc p q))) := by
        rw [this]; exact w080042
      simp only [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,    Nat.succ_mul]
      omega

end w228282.w018871
