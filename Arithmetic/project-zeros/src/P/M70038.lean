module
public import P.M91504
public import P.M89999
public import P.M66825
public import P.M54887
public import P.M09036
public import P.M14346
public import P.M17037
public import P.M85330
public import P.M67381
public import P.M02159

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w094313
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w842327 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (f : w541013.w263970 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.v887503 m r f →
      E.w267190 m r (E.Z ^ k)⁻¹ (E.v500975 f) := by
  intro k
  obtain ⟨k', c₁, w825991⟩ := w541013.w400053 (L := L) 3 k
  obtain ⟨c₂, cF, hIp⟩ := w185903.w272333 hH k'
  obtain ⟨c₃, w040816⟩ := w185903.w301409 (L := L) k'
  obtain ⟨c₄, hB⟩ := w185903.w043343 (L := L) cF
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r f h1 w677183 hmn hr hch => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have w463963 : E.v364617 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w530396 : E.v364617 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have w486294 : E.v364617 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hδ : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos w081952) _)
  obtain ⟨F, hF, rfl⟩ := hch
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · intro _ X H _
    have h0 : E.v500975 (F 0) = 0 := by
      rw [hF.1]
      funext τ j μ
      simp [w541013.v500975]
    simp only [h0, w541013.v153280, E.ℛ.zero, dist_self]
    exact hδ.le
  · obtain ⟨K⟩ := hB E w486294 m r F h1 w677183 hmn hr1 hr hF
    have hn : K.G.n = r := K.n_eq
    have w449104 : r ≤ ⌈E.Z ^ 5⌉₊ := by
      have w329684 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ w081952 (by norm_num)
      exact_mod_cast (hr.trans w329684).trans (Nat.le_ceil _)
    set A : Fin 2 → w131897 → w778835 E.w.D E.top := fun j ω =>
      w909024 (E.w.v072991 1) E.top (E.w.w623945 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 (K.H j) ω) with hA
    have w286148 : ∀ j : Fin 2, w369767 fun ω => (K.Ê ω, K.H j ω) := by
      intro j
      have hU := K.w405995
      fin_cases j
      · exact w063112.w812984 (E' := fun ω => (K.H 1 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (w063112.w523873 hU
            { toFun := fun x => ((x.1, x.2.1), x.2.2), invFun := fun y => (y.1.1, y.1.2, y.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
      · exact w063112.w812984 (E' := fun ω => (K.H 0 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (w063112.w523873 hU
            { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)),
              invFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hD : ∀ j : Fin 2, w369767 (A j) ∧ ∀ ω, E.w.w623945 1 (A j) ω =
        E.w.w623945 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 (K.H j) ω :=
      fun j => w185903.w490656 E w449104 K.Ê (K.H j) (w286148 j)
    have w535100 : ∀ j : Fin 2, v780494 (fun ω => E.w.w623945 1 (A j) ω ≠
        E.w.w623945 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 (K.H j) ω) ≤ E.sc.τ / 4 := by
      intro j
      have w000881 : (fun ω => E.w.w623945 1 (A j) ω ≠
          E.w.w623945 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 (K.H j) ω) = fun _ => False :=
        funext fun ω => by simp [(hD j).2 ω]
      have h0 : v780494 (fun _ : w131897 => False) = 0 := by simp [v780494]
      rw [w000881, h0]
      exact div_nonneg E.sc.w282656.le (by norm_num)
    have hip : ∀ j : Fin 2, w979548 m (E.v500975 (F r)) (E.v500975 (F r)) - (E.Z ^ k')⁻¹ ≤
        w530770 (E.S.v040221 (v705012.w716325 E.ℛ K.G K.C.w740982)) (E.v153280 (E.v500975 (F r)) E.top (A j)) := by
      intro j
      refine hIp E w463963 m r F h1 w677183 hmn hr1 hr hF cF le_rfl K j (A j) (hD j).1 ?_
      have e : (fun ω => E.w.w623945 1 (A j) ω ≠
          E.w.w623945 1 (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) ω) =
          fun ω => E.w.w623945 1 (w205776 (K.g j) fun ω => w909024 (E.w.v072991 1) (K.G.M 0) (K.G.w641148 0 ω)) ω ≠
            E.w.w623945 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.w623945 1 (K.H j) ω := by
        funext ω
        rw [(hD j).2 ω, ne_comm]
      rw [e]
      exact K.agree j
    have hpre : ∀ s ≤ r, E.v524605 m s F := fun s hs =>
      ⟨hF.1, fun i hi => hF.2.1 i (lt_of_lt_of_le hi hs), fun i hi => hF.2.2 i (le_trans hi hs)⟩
    have w408410 : ∀ s ≤ r, w354910.w662836 E.g m (E.v500975 (F s)) := fun s hs => w918175 E ⟨F, hpre s hs, rfl⟩
    have w363919 : ∀ i : {k : Fin K.G.n // 1 ≤ k.1}, E.w323743 m (K.C.w740982 (K.G.n - i.1.1)) (K.G.w990750 i.1.1) := by
      intro i
      refine ⟨h1, hmn, w677183, ?_, (K.adm i.1.1 i.1.2).1⟩
      rw [K.w954104 _ (Nat.sub_le _ _)]
      exact w408410 _ (le_trans (Nat.sub_le _ _) hn.le)
    have hcard : (Fintype.card {k : Fin K.G.n // 1 ≤ k.1} : ℝ) ≤ E.Z ^ 3 := by
      refine le_trans ?_ hr
      have hc := Fintype.card_subtype_le (fun k : Fin K.G.n => 1 ≤ k.1)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc.trans hn.le
    exact w825991 E w371426 m r (E.v500975 (F r)) (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.w740982 (K.G.n - i.1.1))
      (fun i => K.G.w990750 i.1.1) (fun i => K.G.X i.1.1) K.Ê (K.H 0) (K.H 1) (A 0) (A 1)
      (E.S.v040221 (v705012.w716325 E.ℛ K.G K.C.w740982)) hcard h1 w677183 hmn (w408410 r le_rfl) hr w363919 K.w405995 (hD 0).1 (hD 1).1
      (w535100 0) (w535100 1) (w040816 E w530396 m r F h1 w677183 hmn hr1 hr hF cF K) (hip 0) (hip 1)

end w920300.w094313

end
