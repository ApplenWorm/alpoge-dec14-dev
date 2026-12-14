module

public import P.M08508
public import P.M11466
public import P.M80661
public import P.M18526

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

variable (w : w178017)

theorem v467792 (hI : w595660 w.A) {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (w672854 : (w131897 → Γ) → w.A.M.F) (w913280 : Eqv w672854) (w608411 : ∀ X, w369767 X → (w672854 X).v463997 = 0)
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, w369767 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w672854 X) ≤ ε') (hζ : ∀ X, w369767 X → w225675 (w672854 X) ≤ ζ)
    (t : Nat.Primes → (w131897 → Γ × w035071) → w.A.M.F) (ht : ∀ P, w762319 (t P))
    (htp : ∀ P E, w369767 E → w950391 w.A (t P E))
    (r : (P : Nat.Primes) → (w131897 → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, w369767 G → (r P G).v463997 = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ P), w369767 (v908891 (v908891 X Rx) G) →
      γ P ≤ (w.A.pl P).b (w672854 X) ((w.A.pl P).v885041 (t P (v908891 X Rx) ⊞₂ r P G)))
    (w041845 : ∀ P ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ P), w369767 (v908891 (v908891 X Rx) G) →
      w225675 (t P (v908891 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ w225675 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (w220291 : Fin N → w131897 → Γ) (w287636 : Fin N → w131897 → w035071)
    (hU : w369767 fun ω i => (w220291 i ω, w287636 i ω)) (ν : v746865.v001272 w.A) (hν : ν.supp = Ps)
    (w847432 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun i => t P (v908891 (w220291 i) (w287636 i)))) :
    let S : ℝ := N * (R + 2)
    let w194281 : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + w194281) ∧
      dist y (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.w664959 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + w194281 := by
  intro S w194281
  obtain ⟨w969483, w384548⟩ := (w834876 (E := fun i => v908891 (w220291 i) (w287636 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := w384548.w731748
  have hU' : w369767 fun ω i => (w205776 g (w220291 i) ω, w205776 g (w287636 i) ω) := hU.w205776 g
  have w944405 : ∀ P ∈ Ps, (w010284.move ν g).n P =
      (w.A.pl P).v885041 (w381257 Finset.univ fun i => t P (v908891 (w205776 g (w220291 i)) (w205776 g (w287636 i)))) := by
    intro P hP
    show g • ν.n P = _
    rw [w847432 P hP, ← ((w.A.w504797 P g _ 0 (ν.n P)).1), ← w058570.v050755, w093033]
    congr 2
    funext i
    exact (ht P).eqv g _ (w969483 i)
  obtain ⟨y', w907117, w614543, w733573⟩ := w427813 w hI Θ Ps w672854 w913280 w608411 hR hδ hδ1 hy₀ hζ t ht htp r hr hr0 γ ϱ
    hγ w041845 hN (fun i => w205776 g (w220291 i)) (fun i => w205776 g (w287636 i)) hU' I hIn hId (w010284.move ν g) hν w944405
  refine ⟨g⁻¹ • y', IsRat.g w.w727006 w907117 g⁻¹, ?_, ?_⟩
  · have hB : g • w381257 Finset.univ (fun i => w672854 (w220291 i)) = w381257 Finset.univ fun i => w672854 (w205776 g (w220291 i)) := by
      rw [w093033]
      congr 1
      funext i
      exact w913280 g (w220291 i) (w250976.mp (w969483 i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact w614543
  · have hfin : w.A.w152852 (g⁻¹ • y') := (IsRat.g w.w727006 w907117 g⁻¹).fin
    rw [← w010284.w653658 w.d ν g hfin, ← w058570.v050755, smul_inv_smul]
    exact w733573

end w883580
