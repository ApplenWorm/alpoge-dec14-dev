module
public import P.M70864
public import P.M69774
public import P.M48550
public import P.M03106
public import P.M30268

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w903466

variable (w : w178017)

theorem w718519 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {w875734 : ℕ} [NeZero w875734] (w255117 : σ → ℕ)
    [∀ α, NeZero (w255117 α)] (w157548 : ∀ α, w255117 α ∣ w875734) (Ω : σ → ℕ)
    (w756387 : ∀ α, (w131897 → ZMod (w255117 α)) → w.A.M.F) (w677141 S : σ → (w131897 → ZMod w875734) → w.A.M.F)
    (w359842 : ∀ α X, w369767 X → v050344 X (w756387 α X) ∧ (w756387 α X).v463997 = 0)
    (w881476 : ∀ α X, w369767 X → v050344 X (w677141 α X) ∧ (w677141 α X).v463997 = 0)
    (hS : ∀ α X, w369767 X → v050344 X (S α X) ∧ (S α X).v463997 = 0) (r : ℝ≥0) {ρ : ℝ}
    (w776071 : ∀ α (X : w131897 → ZMod w875734), w369767 X →
      dist ((w756387 α (w327977 (w255117 α) X) ⊞₂ r • w851296 w.A.tow058570 (fun ω => (X ω).val / Ω α)) ⊞₂
          (w677141 α X ⊞₂ r • w851296 w.A.tow058570 (fun ω => (X ω).val / Ω α)))
        (S α X ⊞₂ (2 * r) • w851296 w.A.tow058570 (fun ω => (X ω).val / Ω α)) ≤ ρ)
    (L : σ × Fin N → w131897 → ZMod w875734) (hL : w369767 fun ω k => L k ω) :
    dist ((w381257 Finset.univ (fun k : σ × Fin N => w756387 k.1 (w327977 (w255117 k.1) (L k))) ⊞₂
          r • w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ⊞₂
        (w381257 Finset.univ (fun k : σ × Fin N => w677141 k.1 (L k)) ⊞₂
          r • w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)))
      (w381257 Finset.univ (fun k : σ × Fin N => S k.1 (L k)) ⊞₂
          (2 * r) • w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ≤
      ρ * Real.sqrt (Fintype.card σ * N) := by
  classical
  obtain ⟨w161208, w467514⟩ := w834876.1 hL
  haveI w573381 : ∀ k : σ × Fin N, NeZero (w875734 / w255117 k.1) := fun k =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne w875734)) (w157548 k.1))
      (Nat.pos_of_ne_zero (NeZero.ne (w255117 k.1)))).ne'⟩
  have w168253 := (w834876.1 (w789421 (fun k : σ × Fin N => w255117 k.1) (fun k => w875734 / w255117 k.1)
    (fun k => Nat.mul_div_cancel' (w157548 k.1)) L hL)).1
  have w773502 : ∀ k : σ × Fin N, w369767 (w327977 (w255117 k.1) (L k)) := fun k =>
    w063112.w812984 (w168253 k)
  have w455506 : ∀ k : σ × Fin N, Loc (fun ω => (L k ω).val / Ω k.1) := fun k => (w467514.1 k).comp (fun x : ZMod w875734 => x.val / Ω k.1)
  have w205671 : ∀ k : σ × Fin N, w704569 (fun ω => (L k ω).val / Ω k.1) (L k) := fun k ω ω' h => by
    simp only [h]
  have w583444 : w380137 fun k : σ × Fin N => fun ω => (L k ω).val / Ω k.1 := w380137.w318014 w467514 w205671
  have w737560 : w851296 w.A.tow058570 (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) =
      w381257 Finset.univ (fun k : σ × Fin N => w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) :=
    (w950493 w.A w583444 w455506).symm
  have hcf : ∀ k : σ × Fin N, w704569 (w327977 (w255117 k.1) (L k)) (L k) := fun k ω ω' h => by
    simp only [w327977, h]
  have ha : ∀ k : σ × Fin N, v050344 (L k) (w756387 k.1 (w327977 (w255117 k.1) (L k))) ∧
      (w756387 k.1 (w327977 (w255117 k.1) (L k))).v463997 = 0 := fun k =>
    ⟨((w359842 k.1 _ (w773502 k)).1).mono (hcf k), (w359842 k.1 _ (w773502 k)).2⟩
  have hb : ∀ k : σ × Fin N, v050344 (L k) (w677141 k.1 (L k)) ∧ (w677141 k.1 (L k)).v463997 = 0 := fun k => w881476 k.1 _ (w161208 k)
  have hs : ∀ k : σ × Fin N, v050344 (L k) (S k.1 (L k)) ∧ (S k.1 (L k)).v463997 = 0 := fun k => hS k.1 _ (w161208 k)
  have hf : ∀ k : σ × Fin N, v050344 (L k) (w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ∧
      (w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)).v463997 = 0 := fun k =>
    ⟨(w866599 (W := w.A.tow058570) (w455506 k)).mono (w205671 k), w538099 _ (w455506 k)⟩
  rw [w737560, w861139 w.A w467514 _ _ _ ha hb hf r, w216970 w.A w467514 _ _ hs hf r]
  have hcone : ∀ k : σ × Fin N, w848504 (w816920 w.A (L k)) := fun k => w471628 w.A (L k)
  have hx : ∀ k : σ × Fin N, ((w756387 k.1 (w327977 (w255117 k.1) (L k)) ⊞₂
      r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (w677141 k.1 (L k) ⊞₂ r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1))) ∈ w816920 w.A (L k) := fun k =>
    (hcone k).box _ ((hcone k).box _ (ha k) _ ((hcone k).smul r _ (hf k)))
      _ ((hcone k).box _ (hb k) _ ((hcone k).smul r _ (hf k)))
  have hx' : ∀ k : σ × Fin N, (S k.1 (L k) ⊞₂ (2 * r) • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ∈
      w816920 w.A (L k) := fun k => (hcone k).box _ (hs k) _ ((hcone k).smul _ _ (hf k))
  have hsq := w780726 w.A w467514 _ _ hx hx'
  have hk : ∀ k : σ × Fin N, dist ((w756387 k.1 (w327977 (w255117 k.1) (L k)) ⊞₂
      r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (w677141 k.1 (L k) ⊞₂ r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)))
      (S k.1 (L k) ⊞₂ (2 * r) • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ≤ ρ := fun k =>
    w776071 k.1 (L k) (w161208 k)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases isEmpty_or_nonempty (σ × Fin N) with he | w713276
  · have : dist (w381257 Finset.univ fun k : σ × Fin N => ((w756387 k.1 (w327977 (w255117 k.1) (L k)) ⊞₂
        r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (w677141 k.1 (L k) ⊞₂ r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1))))
        (w381257 Finset.univ fun k : σ × Fin N =>
          S k.1 (L k) ⊞₂ (2 * r) • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ^ 2 = 0 := by
      rw [hsq]; simp
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [h0]; simp
  · obtain ⟨k₀⟩ := w713276
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle : ∑ k : σ × Fin N, dist ((w756387 k.1 (w327977 (w255117 k.1) (L k)) ⊞₂
        r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (w677141 k.1 (L k) ⊞₂ r • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)))
        (S k.1 (L k) ⊞₂ (2 * r) • w851296 w.A.tow058570 (fun ω => (L k ω).val / Ω k.1)) ^ 2 ≤
        Fintype.card (σ × Fin N) * ρ ^ 2 := by
      calc _ ≤ ∑ _k : σ × Fin N, ρ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
        _ = _ := by simp
    rw [← hsq] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card (σ × Fin N) * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card (σ × Fin N)) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end w883580
