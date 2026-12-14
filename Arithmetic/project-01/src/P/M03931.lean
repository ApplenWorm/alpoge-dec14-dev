module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494
open Dual
open scoped NNReal ENNReal

public theorem w274787 : w686617 := by
  intro K hP hR _ w736285 hE hC hT hM hW hS hG F _ _ G s g φ x ν m η t inv fin m₀ hν fix hη
  have w667821 : ∀ {v : Valuation F ℝ≥0} {t}, w596148 s v (v489398 w687479 φ x) t → w392972 s g v := fun h =>
    ((K.w151989 F s _ g).2 _ _ h).1.imp fun _ h => h.elim fun _ h => h.1
  have uniq : ∀ {v : Valuation F ℝ≥0} {t t'}, w596148 s v (v489398 w687479 φ x) t → w596148 s v (v489398 w687479 φ x) t' →
      t ≤ t' := fun h ⟨_, T, ψ, hT, e, e'⟩ => e' ▸ ((K.w151989 F s _ g).2 _ _ h).2 T ψ hT.mem e
  refine iSup₂_le fun v' t' => iSup_le fun h' => ENNReal.coe_le_coe.2 ?_
  obtain ⟨𝒞, N, c₁, c₂, norm, ⟨z, w684624, max⟩, closed⟩ := hM F G s g φ x η v' inv fin (w667821 hη) (w667821 h')
  have symm : ∀ {Φ : Type} [Field Φ] [Algebra w687479 Φ] {a b : F →ₐ[w687479] Φ}, w919700 a b → w919700 b a := fun h => by
    obtain ⟨d, e⟩ := ((hP F F).2 _ _ _).2.1.1 h
    exact ((hP F F).2 _ _ _).2.1.2 ⟨((hP F F).2 _ _ _).1 d, by rwa [Set.union_comm]⟩
  have conv : G.w977237 fun _ _ _ a b c => ∀ w, w399005 s w → v810589 s w a b → w578634 w a ∈ 𝒞 → w578634 w b ∈ 𝒞 →
      N (w578634 w a) ≤ N (w578634 w c) ∧ (v810589 s w c b ↔ N (w578634 w c) = N (w578634 w a)) := by
    intro Φ _ _ a b c p e w hw f ha hb
    obtain ⟨τ, -, p', e'⟩ := hT F G s g x F Φ a b (AlgHom.id _ _) inv.1 p
    rw [G.injective _ c (e'.trans e.symm)] at p'
    obtain ⟨t₃, n₃, h₃⟩ := hC F Φ a b c s w g φ x _ _ p p' inv.1 inv.2.1 (inv.2.2 Φ a b c p e) hw f (norm _ ha) (norm _ hb)
    have n := norm _ (closed Φ a b c p e w hw f ha hb)
    rwa [le_antisymm (uniq n₃ n) (uniq n n₃)] at h₃
  have swap : G.w977237 fun _ _ _ a b c => ∀ w, w399005 s w → v810589 s w a b → w578634 w a ∈ 𝒞 → w578634 w b = z →
      N z ≤ N (w578634 w c) ∧ v810589 s w c a := by
    intro Φ _ _ a b c p e w hw f ha hb
    have := conv Φ b a c (symm p) (e.trans (add_comm _ _)) w hw (‹w313336› F F Φ a b s w ((hR Φ s w).1 hw) f).1
      (hb ▸ w684624) ha
    rw [hb] at this
    exact ⟨this.1, this.2.2 (le_antisymm (max _ (closed Φ a b c p e w hw f ha (hb ▸ w684624))) this.1)⟩
  obtain ⟨Φ, _, _, a, b, p⟩ := (hP F F).1 g x inv.1
  obtain ⟨c, e, -⟩ := G.add a b (((hP F F).2 _ _ _).2.1.1 p).1
  obtain ⟨w, weak, w354588, w821038, f⟩ := hE F F Φ a b s g η z p (w667821 hη) ((hR F s z).1 (norm z w684624).1)
  have hw : w399005 s w := (w736285 F F Φ a b s w weak g p (w354588 ▸ w667821 hη) f).2 (w821038 ▸ (norm z w684624).1)
  have cc := closed Φ a b c p e w hw f (w354588 ▸ c₁) (w821038 ▸ w684624)
  have free : v810589 s w c b := by
    by_contra no
    obtain ⟨Ω, _, _, w₀, l, l', w386095, e₁, e₂, w779527, w305471, y, hy⟩ :=
      hW F Φ a b c s w g p weak f (w354588 ▸ w667821 hη) (w667821 (norm _ cc)) no
    have al : ∀ (k : Φ →ₐ[w687479] Ω) (d : F →ₐ[w687479] Φ), w578634 w₀ k = w → w578634 w₀ (k.comp d) = w578634 w d :=
      fun k d h => h ▸ rfl
    have small := hS F G s g Ω w₀ (l.comp c) (l'.comp c) z w386095 ((al _ _ e₂).trans (al _ _ e₁).symm)
      (al _ c e₁ ▸ w667821 (norm _ cc)) (w667821 (norm z w684624)) (fun y h => w305471 y (e₁ ▸ h)) fun Ψ _ _ a' b' c' p' e' u hu f' ha hb =>
        have w032096 : w578634 u a' ∈ 𝒞 := by rwa [ha, al _ c e₁]
        ⟨(swap Ψ a' b' c' p' e' u hu f' w032096 hb).2, w667821 (norm _ (closed Ψ a' b' c' p' e' u hu f' w032096 (hb ▸ w684624)))⟩
    rw [← G.map_pt, ← G.map_pt, e, map_add, map_add, G.map_pt, G.map_pt, G.map_pt, G.map_pt, w779527,
      add_sub_add_right_eq_sub] at small
    exact hG F G s g Ω w₀ (l.comp a) (l'.comp a) ν m η m₀ hν fix (w667821 hη) ((al _ _ e₁).trans w354588)
      ((al _ _ e₂).trans w354588) small y hy
  have eq := (conv Φ a b c p e w hw f (w354588 ▸ c₁) (w821038 ▸ w684624)).2.1 free
  rw [w354588] at eq
  exact (uniq h' (norm _ c₂)).trans ((max _ c₂).trans (((swap Φ a b c p e w hw f (w354588 ▸ c₁) w821038).1.trans eq.le).trans
    (uniq (norm _ c₁) hη)))

end w439130.w611278.w561494
