module

public import P.M91703
public import P.M56080
public import P.M95182

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

variable (w : w178017)

theorem w427813 (hI : w595660 w.A) {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (Θ : Nat.Primes → Type)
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
    (hU : w369767 fun ω i => (w220291 i ω, w287636 i ω))
    (I : Fin N → Finset v642603) (hIn : ∀ i, DependsOn (v908891 (w220291 i) (w287636 i)) (I i : Set v642603))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : v746865.v001272 w.A) (hν : ν.supp = Ps)
    (w847432 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun i => t P (v908891 (w220291 i) (w287636 i)))) :
    let S : ℝ := N * (R + 2)
    let w194281 : ℝ := N * 2000 * S * Real.log (2 * S / δ)
    ∃ y : w.A.M.F, IsRat w.d y (2 * S) (N * D + w194281) ∧
      dist y (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε' + 4 * N * δ ∧
      w.d.w664959 ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (γ P - ε' * ϱ P) - (√N * (ζ + ε') + 16 * N ^ 2 * δ) * ϱ P) + w194281 := by
  obtain ⟨y, x, w729198, hy, hyb, hb, hx0, hxb, hxn, w780612⟩ := w780291 w hI Θ Ps w672854 w913280 w608411 hy₀ hζ t ht
    htp r hr hr0 γ ϱ hγ w041845 hN w220291 w287636 hU I hIn hId ν w847432
  exact w923185 w hN Ps ν hν hR hδ hδ1 γ ϱ w729198 _ y hy hyb hb x hx0 hxb hxn w780612

end w883580
