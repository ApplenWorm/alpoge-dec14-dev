module

public import P.M00513
public import P.M48366
public import P.M68693
public import P.M66102
public import P.M24057
public import P.M50049
public import P.M44888

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

section w135549

private theorem w347389 {Ψ : Type} {n : ℕ} (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) : w694338 none i x p = x (p.1, Fin.rev p.2.1) := rfl

private theorem w400155 {Ψ : Type} {n : ℕ} (a : ℤ) (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) :
    w694338 (some a) i x p = w786356 a (fun l => x (p.1, l)) p.2.1 := rfl

private theorem w262857 {Δ Δ' : Type} (X : w131897 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ γ γ', f γ = f γ' ↔ f' γ = f' γ') :
    w851296 w.A.tow058570 (fun o => f (X o)) = w851296 w.A.tow058570 (fun o => f' (X o)) :=
  w715882 (fun _ _ e => (h _ _).mpr e) (fun _ _ e => (h _ _).mp e)

private theorem w590491 {m : ℕ} (a : ℤ) (Z : Fin (r + 1) → ℤ) (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0)
    (l : Fin (r + 1)) (hl : m < (l : ℕ)) : w786356 a Z l = 0 := by
  rw [w047857.w524310]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < l
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rw [hz k (by omega)]; simp

private theorem w326514 (a : ℤ) (Z : Fin (r + 1) → ℤ) : w786356 (-a) (w786356 a Z) = Z := by
  unfold w786356
  rw [Matrix.mulVec_mulVec, w047857.w700195, neg_add_cancel, w047857.w582252, Matrix.one_mulVec]

private theorem w204771 {m : ℕ} (hm : m ≤ r) (a : ℤ) (Z : Fin (r + 1) → ℤ)
    (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0) (l' : Fin (m + 1)) :
    w786356 a (fun l => Z (Fin.castLE (Nat.succ_le_succ hm) l)) l' =
      w786356 a Z (Fin.castLE (Nat.succ_le_succ hm) l') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k =
      if h : k < r + 1 then ((k.choose (l' : ℕ) : ℤ) * a ^ (k - (l' : ℕ)) * Z ⟨k, h⟩) else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [w047857.w524310]
  trans ∑ k : Fin (m + 1), g k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < r + 1 := by have := k.2; omega
    rw [hg, dif_pos hk]; rfl
  trans ∑ k : Fin (r + 1), g k
  · rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [hg, dif_pos hk, hz ⟨k, hk⟩ (by show m < k; omega), mul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, dif_pos k.2]; rfl

variable {m : ℕ}

private theorem w329511 (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    T γ = T γ' ↔ w886855 hm T γ = w886855 hm T γ' := by
  constructor
  · intro h; funext p; simp only [w886855, h]
  · intro h
    funext ⟨φ, l⟩
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have := congrFun h (φ, ⟨l, by omega⟩)
      simp only [w886855] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this

private theorem w365337 {i : ℕ} (hi : i + m < r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ : Γ) :
    w694338 none i (T γ) = fun _ => 0 := by
  funext p
  rw [w347389]
  apply hz
  have := p.2.2
  rw [Fin.val_rev]; omega

private theorem w459308 (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    w694338 none (j + (r - m)) (T γ) = w694338 none (j + (r - m)) (T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev l : Fin (r + 1)) : ℕ) ≤ j + (r - m) := by rw [Fin.val_rev]; omega
      have := congrFun h (φ, ⟨Fin.rev l, hp⟩)
      simpa only [w347389, Fin.rev_rev] using this
  · intro h
    funext p
    rw [w347389, w347389]
    apply h
    have := p.2.2
    rw [Fin.val_rev]; omega

private theorem w149248 (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    w694338 none j (w886855 hm T γ) = w694338 none j (w886855 hm T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev (⟨l, by omega⟩ : Fin (m + 1)) : Fin (m + 1)) : ℕ) ≤ j := by
        rw [Fin.val_rev]; show m + 1 - ((l : ℕ) + 1) ≤ j; omega
      have := congrFun h (φ, ⟨Fin.rev ⟨l, by omega⟩, hp⟩)
      simp only [w347389, Fin.rev_rev, w886855] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this
  · intro h
    funext p
    rw [w347389, w347389]
    simp only [w886855]
    apply h
    have := p.2.2
    simp only [Fin.coe_castLE, Fin.val_rev]; omega

private theorem w130224 (hm : m ≤ r) {i : ℕ} (hi : i < m) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    w694338 (some a) i (T γ) = w694338 (some a) i (T γ') ↔
      w694338 (some a) i (w886855 hm T γ) = w694338 (some a) i (w886855 hm T γ') := by
  have key : ∀ γ φ (l' : Fin (m + 1)), w786356 a (fun l => w886855 hm T γ (φ, l)) l' =
      w786356 a (fun l => T γ (φ, l)) (Fin.castLE (Nat.succ_le_succ hm) l') :=
    fun γ φ l' => w204771 hm a (fun l => T γ (φ, l)) (fun l h => hz γ φ l h) l'
  constructor
  · intro h
    funext ⟨φ, ⟨l', hl'⟩⟩
    simp only [w400155]
    rw [key, key]
    have := congrFun h (φ, ⟨Fin.castLE (Nat.succ_le_succ hm) l', by simpa using hl'⟩)
    simpa only [w400155] using this
  · intro h
    funext ⟨φ, ⟨l, hl⟩⟩
    have := congrFun h (φ, ⟨⟨l, by omega⟩, hl⟩)
    simp only [w400155] at this ⊢
    rw [key, key] at this
    have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
    rwa [hl'] at this

private theorem w516763 {i : ℕ} (hi : m ≤ i) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    w694338 (some a) i (T γ) = w694338 (some a) i (T γ') ↔ T γ = T γ' := by
  constructor
  · intro h
    have ht : ∀ φ, w786356 a (fun l => T γ (φ, l)) = w786356 a (fun l => T γ' (φ, l)) := by
      intro φ; funext l
      by_cases hl : (l : ℕ) ≤ i
      · have := congrFun h (φ, ⟨l, hl⟩)
        simpa only [w400155] using this
      · rw [w590491 (m := m) a _ (fun l' h' => hz γ φ l' h') l (by omega),
          w590491 (m := m) a _ (fun l' h' => hz γ' φ l' h') l (by omega)]
    funext ⟨φ, l⟩
    have := congrFun (congrArg (w786356 (-a)) (ht φ)) l
    simpa only [w326514] using this
  · intro h; rw [h]

private theorem w822018 (v : v617641) (T : Γ → Φ × Fin (r + 1) → ℤ) (X : w131897 → Γ) (hX : w369767 X) :
    ∃ 𝒦 : Set w.A.M.F, w062227 𝒦 ∧
      (∀ i, i < r → w851296 w.A.tow058570 (fun o => w694338 v i (T (X o))) ∈ 𝒦) ∧
      w851296 w.A.tow058570 (fun o => T (X o)) ∈ 𝒦 := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Γ → (Φ × Fin (r + 1) → ℤ) ⊕ (Φ × Fin (r + 1) → ℤ), ∀ i γ, g i γ =
      if i < r then Sum.inl (fun p => if (p.2 : ℕ) ≤ i then v070966 v (fun l => T γ (p.1, l)) p.2 else 0)
      else Sum.inr (T γ) := ⟨_, fun _ _ => rfl⟩
  have hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b := by
    intro i j hij a b h
    rw [hgd, hgd] at h
    rw [hgd, hgd]
    by_cases hj : j < r
    · have hi : i < r := by omega
      simp only [hj, hi, ↓reduceIte, Sum.inl.injEq] at h ⊢
      funext p
      by_cases hp : (p.2 : ℕ) ≤ i
      · have := congrFun h p
        simp only [hp, show (p.2 : ℕ) ≤ j by omega, ↓reduceIte] at this ⊢
        exact this
      · simp only [hp, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Sum.inr.injEq] at h
      rw [h]
  obtain ⟨𝒦, w209780, hmem⟩ := w798822.w017083 (w := w) X hX g hg
  refine ⟨𝒦, w209780, fun i hi => ?_, ?_⟩
  · have e : w851296 w.A.tow058570 (fun o => w694338 v i (T (X o))) =
        w851296 w.A.tow058570 (fun o => g i (X o)) := by
      refine w262857 (w := w) X (fun γ => w694338 v i (T γ)) (fun γ => g i γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [hi, ↓reduceIte, Sum.inl.injEq]
      constructor
      · intro h; funext p
        by_cases hp : (p.2 : ℕ) ≤ i
        · simp only [hp, ↓reduceIte]; exact congrFun h (p.1, ⟨p.2, hp⟩)
        · simp only [hp, ↓reduceIte]
      · intro h; funext p
        have := congrFun h (p.1, p.2.1)
        simp only [p.2.2, ↓reduceIte] at this
        exact this
    rw [e]; exact hmem i
  · have e : w851296 w.A.tow058570 (fun o => T (X o)) = w851296 w.A.tow058570 (fun o => g r (X o)) := by
      refine w262857 (w := w) X (fun γ => T γ) (fun γ => g r γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [lt_irrefl, ↓reduceIte, Sum.inr.injEq]
    rw [e]; exact hmem r

end w135549

theorem w356972 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : w889322 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => w177996 Z (T γ)) (v493246 q' v ρ₀ Y) (w573252 r v ρ₀ T) (w648824.v670591 sc 5) := by
  exact w659621.w624752 w890153 v ρ₀ hρ Y T hT hq hΓ hnm

theorem w234445 {sc : w816080} (w890153 : w648824.w841544 sc) (v : v617641) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : w889322 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => w177996 Z (T γ)) (v493246 q' v ρ₀ Y) (w968287 ((r : ℝ≥0) + ρ₀) T) (w648824.v670591 sc 5) := by
  exact w930723.w135593 w890153 v ρ₀ hρ Y T hT hq hΓ hnm

theorem w686773 {m : ℕ} (hm : m ≤ r) (a : ℤ) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    w623087 (w573252 (w := w) r (some a) ρ₀ T)
      (w573252 m (some a) (((r - m : ℕ) : ℝ≥0) + ρ₀) (w886855 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, w209780, w775804, w141082⟩ := w822018 (w := w) (some a) T X hX
  have hP : w851296 w.A.tow058570 (fun o => T (X o)) = w851296 w.A.tow058570 (fun o => w886855 hm T (X o)) :=
    w262857 (w := w) X _ _ (w329511 hm T hz)
  have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range m) (Finset.Ico m r) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hk'; omega
  have hlo : w381257 (Finset.range m) (fun i => w851296 w.A.tow058570 fun o => w694338 (some a) i (T (X o))) =
      w381257 (Finset.range m)
        (fun j => w851296 w.A.tow058570 fun o => w694338 (some a) j (w886855 hm T (X o))) := by
    refine w357961.w080701.w368836.w660159 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact w262857 (w := w) X _ _ (w130224 hm hj a T hz)
  have hhi : w381257 (Finset.Ico m r) (fun i => w851296 w.A.tow058570 fun o => w694338 (some a) i (T (X o))) =
      ((r - m : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun o => T (X o)) := by
    rw [w357961.w080701.w368836.w660159
        (v := fun _ => w851296 w.A.tow058570 (fun o => T (X o))) fun i hi => ?_,
      w357961.w080701.w368836.w975095 w209780 w141082, Nat.card_Ico]
    simp only [Finset.mem_Ico] at hi
    exact w262857 (w := w) X _ _ (w516763 hi.1 a T hz)
  have w597198 : w381257 (Finset.range m)
      (fun i => w851296 w.A.tow058570 fun o => w694338 (some a) i (T (X o))) ∈ 𝒦 :=
    w883580.w517659 w209780 _ fun i hi => w775804 i (by simp only [Finset.mem_range] at hi; omega)
  simp only [w573252, w871600, v211162, w184575]
  rw [hsplit, w883580.w036471 w209780 hd fun i hi => w775804 i (by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega), hhi,
    w903466.w062227.v084743 w209780 w597198 (w209780.smul _ _ w141082) (w209780.smul _ _ w141082), w903466.w224828, hlo, hP]
  exact (dist_self _).le

theorem w241155 {m : ℕ} (hm : m ≤ r) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    w623087 (w573252 (w := w) r none ρ₀ T) (w573252 m none ρ₀ (w886855 hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, w209780, w775804, -⟩ := w822018 (w := w) none T X hX
  have hP : w851296 w.A.tow058570 (fun o => T (X o)) = w851296 w.A.tow058570 (fun o => w886855 hm T (X o)) :=
    w262857 (w := w) X _ _ (w329511 hm T hz)
  have hsplit : Finset.range r =
      Finset.range (r - m) ∪ (Finset.range m).map (addRightEmbedding (r - m)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hk
      by_cases hk' : k < r - m
      · exact Or.inl hk'
      · exact Or.inr ⟨k - (r - m), by omega, by omega⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Finset.range (r - m)) ((Finset.range m).map (addRightEmbedding (r - m))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_map, addRightEmbedding_apply] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    omega
  have w428092 : w381257 ((Finset.range m).map (addRightEmbedding (r - m)))
      (fun i => w851296 w.A.tow058570 fun o => w694338 none i (T (X o))) =
      w381257 (Finset.range m) (fun j => w851296 w.A.tow058570 fun o => w694338 none (j + (r - m)) (T (X o))) :=
    w357961.w080701.w368836.w200271 w209780 (addRightEmbedding (r - m)) fun i hi => w775804 _ (by
      simp only [Finset.mem_range] at hi; simp only [addRightEmbedding_apply]; omega)
  have w579418 : w381257 (Finset.range (r - m)) (fun i => w851296 w.A.tow058570 fun o => w694338 none i (T (X o))) = 0 :=
    w357961.w080701.w728385 fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [w365337 (m := m) (i := i) (by omega) T hz]
      exact w246748 _
  have hA : w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w694338 none i (T (X o))) =
      w381257 (Finset.range m) (fun j => w851296 w.A.tow058570 fun o => w694338 none j (w886855 hm T (X o))) := by
    rw [hsplit, w883580.w036471 w209780 hd fun i hi => w775804 i (by
        rw [← hsplit] at hi; simpa only [Finset.mem_range] using hi), w579418, w903466.w305512, w428092]
    refine w357961.w080701.w368836.w660159 fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact w262857 (w := w) X (fun γ => w694338 none (j + (r - m)) (T γ))
      (fun γ => w694338 none j (w886855 hm T γ))
      fun γ γ' => (w459308 hm hj T hz γ γ').trans (w149248 hm hj T hz γ γ').symm
  simp only [w573252, w871600, v211162, w184575]
  rw [hA, hP]
  exact (dist_self _).le

end w920300.v173046
