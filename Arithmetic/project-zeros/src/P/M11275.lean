module
public import P.M25431
public import P.M85243
public import P.M26956
public import P.M38826
public import P.M00006
public import P.M35056
public import P.M60625
public import P.M50969
public import P.M57587
public import P.M59184

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875

open w883580 w357961 w357961.w080701 w903466 w920300

theorem w064994 (hH : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w178017), w595660 w.A →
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
    ∀ (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : w131897 → ∀ k : σ × Fin N, ZMod (q k.1), w369767 X → w.v090508 (y.Y X) R D o ∧
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (w856897 : σ → ℕ) [∀ α, NeZero (w856897 α)], (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (w856897 α) P) →
      (∀ α ∈ ch, (w856897 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : w131897 → v476208 N ch q w856897) (Z : w131897 → w441683 N ch q q'), w369767 (v908891 C Z) →
      dist (w831599 Z (pre N ch q q' w856897 y (S ^ 10).toNNReal C Z))
          ((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
            (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)).Y Z) ≤
        (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀⟩ := w469881.w799384 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z w160648 σ _ _ N a q Ω _ w617340 J M hM w199363 w951312 ch q' _ h5 w402867 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 w432260 w116903 ho hε0 w316566 w856897 _ hcop w924071 C Z w858106
  obtain ⟨X₁, E, X', hU, hrm, w707145, hch, hoff⟩ := w636875.w612520 N ch q q' w856897 w C Z w858106
  set ρ : ℝ≥0 := (S ^ 10).toNNReal with hρ
  have w088852 : (100 : ℝ) ≤ S := w160648.w297860.trans w160648.w687568
  have hT : 0 < sc.T := by linarith [sc.w487912]
  have w653026 : 1 ≤ ρ := by
    rw [hρ, ← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (one_le_pow₀ (by linarith))
  have hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (w606825 ch X₁ E X' k) ⊞₂ ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • w851296 w.A.tow058570 (v908891 (X₁ k) (E k))) ^ 2 ≤ 100 / Real.sqrt sc.T := by
    intro k hk
    have w399732 : w369767 (fun o => (X₁ k o, E k o, X' k o)) :=
      ((w834876 (E := fun k o => (X₁ k o, E k o, X' k o))).1 hU).1 k
    have h1 := (hc₀ c hc w hw sc g S z w160648 (a k.1) (w617340.tiles k.1) (q k.1) (w617340.w221366 k.1) (J k.1) (M k.1)
      (hM k.1) (w199363 k.1) (w951312 k.1) (q' k.1) (h5 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (w856897 k.1) (hcop k.1 hk)
      (w924071 k.1 hk) (X₁ k) (E k) (X' k) w399732).2 ρ w653026
    have hrv : w606825 ch X₁ E X' k = fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
        ((w856897 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
      funext o
      simp only [w606825, if_pos hk]
    rw [hrv]
    exact h1
  have w728137 := w493791.w307334 J ζ' X₁ E X' hU ρ (by positivity) hδ
  have w759487 := w493791.w027242 J ζ' Z X₁ E X' hU (fun k hk ω => (hch k hk ω).2.2) hoff
  have w126757 : w369767 (fun ω k => w606825 ch X₁ E X' k ω) := w493791.w403833 X₁ E X' hU
  have w590547 := (hy (fun ω k => w606825 ch X₁ E X' k ω) w126757).2
  have w903429 : (fun o => w636875.v482624 N ch q q' w856897 (C o, Z o)) = fun o k => w606825 ch X₁ E X' k o := by
    funext o k
    exact hrm k o
  have hpre : w636875.pre N ch q q' w856897 y ρ C Z =
      y.Y (fun o k => w606825 ch X₁ E X' k o) ⊞₂ ρ • w.w091211 ch X₁ E := by
    unfold w636875.pre
    rw [w903429, w707145]
  have hcan := w493791.w744235 (w := w)
    (w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
      (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)) C Z w858106 ρ
  have w143865 : (0 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt sc.T)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]
    norm_num
  have w264161 : (100 : ℝ) ≤ S ^ 20 := w088852.trans (le_self_pow₀ (by linarith) (by norm_num))
  have key : 100 / Real.sqrt sc.T ≤ (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, hsq, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right w264161 (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hB : 0 ≤ S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hT.le _)) (Real.sqrt_nonneg _)
  have h2 : dist (w.w300709 N J (w606825 ch X₁ E X') ⊞₂ ρ • w.w091211 ch X₁ E)
      ((w381257 Finset.univ fun k : σ × Fin N =>
        if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.w091211 ch X₁ E) ≤
      S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hB two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt w143865]
    calc _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (100 / Real.sqrt sc.T) := w728137
      _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left key w143865
      _ = _ := mul_comm _ _
  have h1 : dist (y.Y (fun o k => w606825 ch X₁ E X' k o) ⊞₂ ρ • w.w091211 ch X₁ E)
      (w.w300709 N J (w606825 ch X₁ E X') ⊞₂ ρ • w.w091211 ch X₁ E) ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    (w357961.w080701.w181844.w834225 _ _ _).trans w590547
  calc dist (w831599 Z (w636875.pre N ch q q' w856897 y ρ C Z))
        ((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
          (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)).Y Z)
      = dist (w831599 Z (w636875.pre N ch q q' w856897 y ρ C Z))
        (w831599 Z ((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
          (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)).Y Z ⊞₂ ρ • w851296 w.A.tow058570 C)) := by
        rw [hcan]
    _ ≤ dist (w636875.pre N ch q q' w856897 y ρ C Z)
        ((w889322.box (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).tow889322)
          (w889322.v361912 fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).tow889322)).Y Z ⊞₂ ρ • w851296 w.A.tow058570 C) :=
        w357961.w080701.w181844.w207485 Z _ _
    _ ≤ dist (y.Y (fun o k => w606825 ch X₁ E X' k o) ⊞₂ ρ • w.w091211 ch X₁ E)
          (w.w300709 N J (w606825 ch X₁ E X') ⊞₂ ρ • w.w091211 ch X₁ E) +
        dist (w.w300709 N J (w606825 ch X₁ E X') ⊞₂ ρ • w.w091211 ch X₁ E)
          ((w381257 Finset.univ fun k : σ × Fin N =>
            if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.w091211 ch X₁ E) := by
        rw [hpre, w707145, w759487]
        exact dist_triangle _ _ _
    _ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) +
        S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := add_le_add h1 h2
    _ = (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by ring

end w920300.w636875
