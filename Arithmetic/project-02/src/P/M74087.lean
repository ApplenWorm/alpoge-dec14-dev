import P.M36065
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w738730 : w153013 := by
  intro G K hT L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 w713276
  have hC := G.w482450
  have hV := hM.tow398337
  obtain ⟨f1, f2, -, w816711⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)
  unfold w289150.v113546
  generalize S.w278090 β = φ at *
  obtain ⟨c₁, w564439, -, e1⟩ := (hM.par β).2.2 hβ
  obtain ⟨c₂, w838923, -, e2⟩ := (hM.par φ).2.2 f1
  have w844658 : ∀ γ, M.v γ.1 (M.par γ) = 1 := fun γ => (K.coord L Ω F t hB X b S M hM γ).2.2.1
  have nz : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using w844658 γ
  have w486047 : ∀ γ c, M.par γ * M.par (S.w224517 γ) = algebraMap Ω F c →
      M.v (S.w224517 γ).1 (M.par γ) = b.1 c ∧ M.v γ.1 (M.par (S.w224517 γ)) = b.1 c := fun γ c h =>
    ⟨by rw [← hV.ext (S.w224517 γ).1, ← h, map_mul, w844658, mul_one], by rw [← hV.ext γ.1, ← h, map_mul, w844658, one_mul]⟩
  have w802905 := S.other β (S.w842525.mp hβ)
  have w538570 := S.other φ (S.w842525.mp f1)
  let s : S.ι → Ω := fun i => if i = β.1 then 1 else if i = (S.w224517 β).1 then c₁⁻¹ else (c₁ * c₂)⁻¹
  have s0 : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]
    split_ifs
    exacts [one_ne_zero, inv_ne_zero w564439, inv_ne_zero (mul_ne_zero w564439 w838923)]
  have s1 : s β.1 = 1 := if_pos rfl
  have s2 : s (S.w224517 β).1 = c₁⁻¹ := (if_neg w802905).trans (if_pos rfl)
  have w624511 : s (S.w224517 φ).1 = c₁⁻¹ := tt ▸ s2
  have w886459 : s φ.1 = (c₁ * c₂)⁻¹ := (if_neg w713276).trans (if_neg (tt ▸ w538570.symm))
  have a1 : M.v β.1 (M.par β)⁻¹ = b.1 (s β.1) := by rw [s1, map_inv₀, w844658, inv_one, map_one]
  have a2 : M.v (S.w224517 β).1 (M.par β)⁻¹ = b.1 (s (S.w224517 β).1) := by rw [s2, map_inv₀, map_inv₀, (w486047 β _ e1).1]
  have a3 : M.v (S.w224517 φ).1 (c₁ • M.par (S.w224517 φ))⁻¹ = b.1 (s (S.w224517 φ).1) := by
    rw [w624511, map_inv₀, map_inv₀, hV.w098248, w844658, mul_one]
  have w560602 : M.v φ.1 (c₁ • M.par (S.w224517 φ))⁻¹ = b.1 (s φ.1) := by
    rw [w886459, map_inv₀, map_inv₀, hV.w098248, (w486047 φ _ e2).2, map_mul]
  have ex : ∀ γ ∈ S.v259673, ∃ g : F, (M.v γ.1 g = b.1 (s γ.1) ∧ M.v (S.w224517 γ).1 g = b.1 (s (S.w224517 γ).1)) ∧
      (γ = β ∨ γ = S.w224517 β → g = (M.par β)⁻¹) ∧ (γ = φ ∨ γ = S.w224517 φ → g = (c₁ • M.par (S.w224517 φ))⁻¹) := by
    intro γ hγ
    by_cases p1 : γ = β ∨ γ = S.w224517 β
    · refine ⟨_, ?_, fun _ => rfl, fun p2 => False.elim ?_⟩
      · rcases p1 with rfl | rfl
        exacts [⟨a1, a2⟩, ⟨a2, by rwa [S.w460929]⟩]
      · rcases p1 with rfl | rfl <;> rcases p2 with h | h
        exacts [f2 h.symm, w802905 (tt.symm.trans (congrArg _ h.symm)), w538570 (tt.trans (congrArg _ h)),
          f2 (S.w818513 h).symm]
    by_cases p2 : γ = φ ∨ γ = S.w224517 φ
    · refine ⟨_, ?_, fun h => (p1 h).elim, fun _ => rfl⟩
      rcases p2 with rfl | rfl
      exacts [⟨w560602, a3⟩, ⟨a3, by rwa [S.w460929]⟩]
    · obtain ⟨g, hg⟩ := (hT L Ω F t hB X b S M hM γ hγ).2 _ _ (s0 γ.1) (s0 (S.w224517 γ).1)
      exact ⟨g, hg, fun h => (p1 h).elim, fun h => (p2 h).elim⟩
  choose! g g1 g2 w731638 using ex
  obtain ⟨r, -, r1, -⟩ := w939607 S.w224517 S.v259673 (fun _ => S.w093545.mpr) (fun γ _ => S.w460929 γ)
    (fun _ => S.w842525.mp) (fun _ => True) fun _ _ => .inl trivial
  let H : S.w931005 → F := fun γ => if γ ∈ r then g γ else g (S.w224517 γ)
  have H0 : ∀ γ ∈ S.v259673, H (S.w224517 γ) = H γ ∧ M.v γ.1 (H γ) = b.1 (s γ.1) := fun γ hγ => by
    by_cases h : γ ∈ r
    · simp only [H, if_pos h, if_neg ((r1 γ hγ).mp h), S.w460929]
      exact ⟨trivial, (g1 γ hγ).1⟩
    · simp only [H, if_neg h, if_pos (not_not.mp ((r1 γ hγ).not.mp h))]
      exact ⟨trivial, by simpa only [S.w460929] using (g1 _ (S.w093545.mpr hγ)).2⟩
  have H1 : H β = (M.par β)⁻¹ := by
    simp only [H, g2 β hβ (.inl rfl), g2 _ (S.w093545.mpr hβ) (.inr rfl), ite_self]
  have H2 : H φ = (c₁ • M.par (S.w224517 φ))⁻¹ := by
    simp only [H, w731638 φ f1 (.inl rfl), w731638 _ (S.w093545.mpr f1) (.inr rfl), ite_self]
  have inv : ∀ γ : S.w931005, γ.2.v121985 (M.red γ.1 (M.par γ)⁻¹) = -1 := fun γ => by
    rw [hV.w675989 (w844658 γ), γ.2.w926864 hC.w633397 ((hV.w978195 (w844658 γ).le).mp (w844658 γ)), (hM.par γ).2.1]
  have cF : algebraMap Ω F c₁ ≠ 0 := (map_ne_zero _).mpr w564439
  refine ⟨s, H, s0, s1, ?_, H0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [w886459, map_inv₀, w012748, map_mul, w309752 ((map_ne_zero _).mpr w564439) ((map_ne_zero _).mpr w838923), w289150.v725453,
      w289150.v725453, (w486047 β _ e1).1, (w486047 φ _ e2).1]
  · rw [H1, x.w926864 hC.w633397 (nz β), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx, neg_zero]
  · rw [H2, x.w926864 hC.w633397 (smul_ne_zero w564439 (nz _)), Algebra.smul_def,
      x.w107207 hC.w633397 hC.w041664 w564439,
      (K.clear L Ω F t hB X b S M hM _).2.1 (S.w093545.mpr f1) x (M.w506214.mpr hx), neg_zero]
  · rw [w289150.w199037, s1, H1, inv_one, one_smul, inv]
  · rw [w289150.w199037, s2, (H0 β hβ).1, H1, inv_inv, Algebra.smul_def, ← e1, mul_comm, inv_mul_cancel_left₀ (nz β),
      (hM.par _).2.1]
  · rw [w289150.w199037, w624511, (H0 φ f1).1, H2, inv_inv, smul_inv₀, smul_inv_smul₀ w564439, inv]
  · rw [w289150.w199037, w886459, H2, inv_inv, smul_inv₀, mul_comm, mul_smul, smul_inv_smul₀ w564439, Algebra.smul_def, ← e2,
      mul_inv_cancel_right₀ (nz _), (hM.par _).2.1]

end w439130.w902588.w281130
