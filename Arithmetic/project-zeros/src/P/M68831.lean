module

public import P.M25431
public import P.M85243
public import P.M26956
public import P.M38826
public import P.M84256
public import P.M52893
public import P.M81327
public import P.M00006
import P.M57371
import P.M23301
import P.M30268
import P.M47067
import P.M70864

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875.w430795

open w883580 w357961 w357961.w080701 w903466 w920300

namespace w450418

theorem w784502 {A : v746865} {Γ Δ : Type} {Y : w131897 → Γ} {Z : w131897 → Δ} (h : w704569 Y Z) {y : A.M.F}
    (hy : v050344 Y y) : v050344 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

end w450418

open w450418 in
theorem w824627 (hH : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w178017), w595660 w.A →
    ∀ (sc : w816080) (g : w566519) (S z : ℝ), w698470 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.w514595 sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.w514595 sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → w551197 w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : w131897 → ZMod (q' α)), w369767 X →
        |w225675 ((ζ' α h).Y X) ^ 2 - w081091 sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
    ∀ (w856897 : σ → ℕ) [∀ α, NeZero (w856897 α)], (∀ α ∈ ch, w856897 α = w484347 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (w856897 α) P) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : w131897 → v476208 N ch q w856897) (Z : w131897 → w441683 N ch q q'), w369767 (v908891 C Z) →
      w530770 (w.w300709 N J fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k) (w851296 w.A.tow058570 C) ≤
        100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
  classical
  obtain ⟨c₁, h₁⟩ := w920300.w469881.w799384 hH
  refine ⟨c₁, ?_⟩
  intro c hc w hw sc g S z w160648 σ _ _ N a q Ω _ hF J M hM w229801 w083861 ch q' _ w693152 w423161 ζ' hζ' m Q A _ _ _ _ _ w856897 _
    _ hcop w924071 C Z w858106
  obtain ⟨X₁, E, X', hU, w329077, hcell, -, -⟩ := w612520 N ch q q' w856897 w C Z w858106
  have w573381 : (fun k ω => v482624 N ch q q' w856897 (C ω, Z ω) k) = w606825 ch X₁ E X' :=
    funext fun k => funext fun ω => w329077 k ω
  rw [w573381, hcell]
  set V : ∀ k : σ × Fin N, w131897 → ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) :=
    fun k ω => (X₁ k ω, E k ω, X' k ω) with w885043
  have hUV : w369767 fun ω k => V k ω := hU
  have w418712 : w380137 V := (w834876.1 hUV).2
  have w774620 : ∀ k, w369767 (V k) := (w834876.1 hUV).1
  have w937202 : ∀ k, w369767 (w606825 ch X₁ E X' k) := by
    intro k
    let hk : ZMod (w856897 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun b =>
      if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((w856897 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
    let e : ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) ≃ ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) :=
      { toFun := fun p => (p.1 + hk p.2, p.2)
        invFun := fun p => (p.1 - hk p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h1 := w063112.w523873 (w774620 k) e
    have h2 : (fun ω => e (V k ω)) = v908891 (w606825 ch X₁ E X' k) (fun ω => (E k ω, X' k ω)) := by
      funext ω
      simp only [e, hk, Equiv.coe_fn_mk, w606825, v908891, w885043]
      by_cases hk' : k.1 ∈ ch <;> simp [hk', add_assoc]
    rw [h2] at h1
    exact w369767.v206528 h1
  have w990265 : ∀ k, w704569 (w606825 ch X₁ E X' k) (V k) := by
    intro k ω ω' h
    simp only [w885043, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [w606825, h1, h2, h3]
  let w320304 : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (w856897 k.1) :=
    fun _ x => (x.1, x.2.1)
  have hV2 : w380137 fun k => w320304 k ∘ V k := w883580.w908958 w418712 w320304
  have hL2 : ∀ k, Loc (w320304 k ∘ V k) := hV2.1
  have w286148 : ∀ k, v908891 (X₁ k) (E k) = w320304 k ∘ V k := fun k => funext fun ω => rfl
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570) hV2
    (x := fun k => w851296 w.A.tow058570 (w320304 k ∘ V k)) fun k => ⟨w386961 (hL2 k), w866599 (hL2 k)⟩
  set y : σ × Fin N → w.A.M.F := fun k => if k.1 ∈ ch then w851296 w.A.tow058570 (v908891 (X₁ k) (E k)) else 0
    with w198322
  have hcp : w.w091211 ch X₁ E = w381257 Finset.univ y := by
    unfold w178017.w091211
    exact w206857.w482313 w209780 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => by rw [w286148 k]; exact hmem k
  set x : σ × Fin N → w.A.M.F := fun k => (J k.1).Y (w606825 ch X₁ E X' k) with w099048
  have hx : ∀ k, (x k).v463997 = 0 ∧ v050344 (V k) (x k) := fun k =>
    ⟨(J k.1).mean _ (w937202 k), w784502 (w990265 k) ((J k.1).fix _ (w937202 k))⟩
  have hy : ∀ k, (y k).v463997 = 0 ∧ v050344 (V k) (y k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · simp only [w198322, if_pos hk]
      rw [w286148 k]
      refine ⟨w883580.w538099 _ (hL2 k), w784502 (fun ω ω' h => by simp only [Function.comp, h]) (w866599 (hL2 k))⟩
    · simp only [w198322, if_neg hk]
      exact ⟨w560912.w745794, (w140289 _).1.zero⟩
  have w363308 : w.w300709 N J (w606825 ch X₁ E X') = w381257 Finset.univ x := by
    unfold w178017.w300709 w178017.v377735
    rfl
  rw [w363308, hcp, (w883580.w154686 w418712 hx hy).2.2]
  have w404670 : 0 ≤ 100 / Real.sqrt sc.T := by positivity
  have w220495 : ∀ k : σ × Fin N, w530770 (x k) (y k) ≤ 100 / Real.sqrt sc.T := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have w776071 := (h₁ c hc w hw sc g S z w160648 (a k.1) (hF.tiles k.1) (q k.1) (hF.w221366 k.1) (J k.1) (M k.1)
        (hM k.1) (w229801 k.1) (w083861 k.1) (q' k.1) (w693152 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (w856897 k.1) (hcop k.1 hk)
        (w924071 k.1 hk) (X₁ k) (E k) (X' k) (w774620 k)).1
      have hxk : x k = (J k.1).Y fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
          ((w856897 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
        show (J k.1).Y (w606825 ch X₁ E X' k) = _
        congr 1
        funext o
        simp [w606825, hk]
      rw [hxk]
      simp only [w198322, if_pos hk]
      exact (le_abs_self _).trans w776071
    · simp only [w198322, if_neg hk, w087532]
      exact w404670
  calc ∑ k, w530770 (x k) (y k) ≤ ∑ _k : σ × Fin N, 100 / Real.sqrt sc.T := Finset.sum_le_sum fun k _ => w220495 k
    _ = 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      ring

end w920300.w636875.w430795

end
