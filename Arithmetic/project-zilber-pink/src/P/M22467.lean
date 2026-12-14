module
public import P.M71341
public import P.M92514
public import P.M80661
public import P.M24248
public import P.M50030
public import P.M31825
import P.M62551
import P.M09290
import P.M81169
import P.M79006
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w780291 (hI : w595660 w.tov166225) {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (Θ : v921748 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (v921748 L))
    (w672854 : (w131897 → Γ) → w.W.M.F) (w913280 : Eqv w672854) (w608411 : ∀ X, w369767 X → w521195 (w672854 X))
    {R D ε' ζ δ : ℝ}
    (hy₀ : ∀ X, w369767 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (w672854 X) ≤ ε' ∧ w225675 (w962033 y₀) ≤ δ)
    (hζ : ∀ X, w369767 X → w225675 (w672854 X) ≤ ζ)
    (t : v921748 L → (w131897 → Γ × w035071) → w.W.M.F) (ht : ∀ p, w762319 (t p))
    (htp : ∀ p E, w369767 E → w950391 w.tov166225 (t p E))
    (r : (p : v921748 L) → (w131897 → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, w369767 G → w521195 (r p G)) (γ ϱ : v921748 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ p), w369767 (v908891 (v908891 X Rx) G) →
      γ p ≤ (w.v485645 p).b (w672854 X) ((w.v485645 p).v885041 (t p (v908891 X Rx) ⊞₂ r p G)))
    (w041845 : ∀ p ∈ Ps, ∀ (X : w131897 → Γ) (Rx : w131897 → w035071) (G : w131897 → Θ p), w369767 (v908891 (v908891 X Rx) G) →
      w225675 (t p (v908891 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ w225675 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (w220291 : Fin N → w131897 → Γ) (w287636 : Fin N → w131897 → w035071)
    (hU : w369767 fun ω i => (w220291 i ω, w287636 i ω))
    (I : Fin N → Finset v642603) (hIn : ∀ i, DependsOn (v908891 (w220291 i) (w287636 i)) (I i : Set v642603))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : w.v001272)
    (w847432 : ∀ p ∈ Ps, ν.n p = (w.v485645 p).v885041 (w381257 Finset.univ fun i => t p (v908891 (w220291 i) (w287636 i)))) :
    ∃ (y : Fin N → w.W.M.F) (x : v921748 L → w.W.M.F), (∀ p ∈ Ps, 0 ≤ ϱ p) ∧
      (∀ i, w.IsRat (y i) R D) ∧ (∀ i, w225675 (w962033 (y i)) ≤ δ) ∧
      dist (w381257 Finset.univ y) (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε' + N * δ ∧
      w225675 (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ζ ∧ (∀ p, w521195 (x p)) ∧
      (∀ p ∈ Ps, ∀ i, γ p - ε' * ϱ p ≤ (w.v485645 p).b (y i) ((w.v485645 p).v885041 (x p))) ∧
      (∀ p ∈ Ps, w225675 (x p) ≤ 3 * N * ϱ p) ∧
      (∀ p ∈ Ps, dist ((w.v485645 p).v885041 (x p)) (ν.n p) ≤ ϱ p) := by
  haveI : w.W.IsDense := w.tov166225.w175832
  obtain ⟨w969483, w384548⟩ := (w834876 (E := fun i => v908891 (w220291 i) (w287636 i))).mp hU
  obtain ⟨y, hyR, w590547, hyp, hyb, hyo⟩ := w599260 w w672854 w913280 w608411 hy₀ hN w220291 w287636 hU I hIn hId
  classical
  choose G J w485398 w690464 w419380 using fun p => w945056 (Θ p) (Finset.univ.biUnion I)
  have w852667 : ∀ p, DependsOn (G p) (J p : Set v642603) := fun p => w063112.w963161 (w419380 p)
  have w806241 : DependsOn (fun ω i => (w220291 i ω, w287636 i ω)) ((Finset.univ.biUnion I : Finset v642603) : Set v642603) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have w498175 : ∀ p, Indep (G p) fun ω i => (w220291 i ω, w287636 i ω) := fun p =>
    w188743 (w852667 p) w806241 (w485398 p).symm
  have w626430 : ∀ p i, w369767 (v908891 (v908891 (w220291 i) (w287636 i)) (G p)) := fun p i =>
    w250976.mpr ⟨w969483 i, w690464 p, ((w498175 p).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have w729198 : ∀ p ∈ Ps, 0 ≤ ϱ p := by
    intro p hp
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (w603083 _) (w041845 p hp (w220291 i0) (w287636 i0) (G p) (w626430 p i0)).2
  have hZT : ∀ α, w704569 (v908891 (w220291 α) (w287636 α)) (fun ω i => (w220291 i ω, w287636 i ω)) := fun α ω ω' h => congrFun h α
  have w743664 : ∀ p, Indep (fun ω α => v908891 (w220291 α) (w287636 α) ω) (G p) := fun p => (w498175 p).symm
  let K : Fin N → Set w.W.M.F := fun α => {u | v050344 (v908891 (w220291 α) (w287636 α)) u ∧ w521195 u}
  have hK : ∀ α, w848504 (K α) := fun α =>
    ⟨⟨v887503.w918122 _, w368836.w019281⟩, fun c u hu => ⟨w181844.w979112 hu.1 c,
      w.tov166225.w038301.2.2 c u hu.2⟩, fun u hu v w573381 => ⟨w181844.w005887 hu.1 w573381.1,
      w.tov166225.w038301.2.1 u v hu.2 w573381.2⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, w521195 u ∧ v050344 (v908891 (w220291 α) (w287636 α)) u := fun α u hu => ⟨hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.W.M.F) ∈ K α := fun α => (hK α).zero
  have w858620 : ∀ p α, t p (v908891 (w220291 α) (w287636 α)) ∈ K α := fun p α =>
    ⟨(ht p).eqv.v062926 (w969483 α), (ht p).w252960 _ (w969483 α)⟩
  have w791419 : ∀ α, w672854 (w220291 α) ∈ K α := fun α =>
    ⟨(w913280.v062926 (w250976.mp (w969483 α)).1).mono (fun ω ω' h => congrArg Prod.fst h),
      w608411 _ (w250976.mp (w969483 α)).1⟩
  have w223934 : w381257 (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.W.M.F)) = 0 := w352282.w131576 fun _ _ => rfl
  have w764960 : ∀ p, v050344 (G p) (r p (G p)) := fun p => (hr p).v062926 (w690464 p)
  have w342705 : ∀ p, w521195 (r p (G p)) := fun p => hr0 p (G p) (w690464 p)
  have w830639 : ∀ p, v050344 (G p) (0 : w.W.M.F) := fun p => (w140289 _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have w396909 : 0 ≤ ζ := le_trans (w603083 _) (hζ _ (w250976.mp (w969483 i0)).1)
  have hb : w225675 (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ζ := by
    have h := (w890687 w384548 (v724198.w873154 (Loc.v361912 w384548.1)) hK hKN (x := fun i => w672854 (w220291 i))
      (x' := fun _ => 0) w791419 h0K (y := 0) (y' := 0) (v887503.w918122 _) (v887503.w918122 _)).2.1
    simp only [w223934, w360789, dist_self] at h
    have hs : ∑ i, dist (w672854 (w220291 i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (w603083 _) (hζ _ (w250976.mp (w969483 i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : w225675 (w381257 Finset.univ fun i => w672854 (w220291 i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun p => (w381257 Finset.univ fun i => t p (v908891 (w220291 i) (w287636 i))) ⊞₂ r p (G p), w729198, hyR, hyp, hyb,
    hb, ?_, ?_, ?_, ?_⟩
  · intro p
    exact w.tov166225.w038301.2.1 _ _ (w890687 w384548 (w743664 p) hK hKN (x := fun i => t p (v908891 (w220291 i) (w287636 i)))
      (x' := fun _ => 0) (w858620 p) h0K (w764960 p) (w830639 p)).1 (w342705 p)
  · intro p hp i
    have w358124 : (y i).v463997 = 0 := (hyR i).mean
    have w180707 : (w672854 (w220291 i)).v463997 = 0 := (w608411 _ (w250976.mp (w969483 i)).1).v463997
    have w797009 : (t p (v908891 (w220291 i) (w287636 i)) ⊞₂ r p (G p)).v463997 = 0 :=
      (w.tov166225.w038301.2.1 _ _ (w858620 p i).2 (w342705 p)).v463997
    have hlip := w157526 (w.v485645 p) w358124 w180707 (((w.v485645 p).w453492
      (t p (v908891 (w220291 i) (w287636 i)) ⊞₂ r p (G p)) 0).2.1)
    rw [(w.v485645 p).w128974, w738729 w797009] at hlip
    have hn := (w041845 p hp (w220291 i) (w287636 i) (G p) (w626430 p i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (w590547 i)
    have hm : dist (y i) (w672854 (w220291 i)) * w225675 (t p (v908891 (w220291 i) (w287636 i)) ⊞₂ r p (G p)) ≤ ε' * ϱ p :=
      mul_le_mul (w590547 i) hn (w603083 _) hε
    have hg := hγ p hp (w220291 i) (w287636 i) (G p) (w626430 p i)
    have h1 : γ p - ε' * ϱ p ≤ (w.v485645 p).b (y i) ((w.v485645 p).v885041 (t p (v908891 (w220291 i) (w287636 i)) ⊞₂ r p (G p))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, v050344 (w886509 (I j)) (t p (v908891 (w220291 j) (w287636 j))) := fun j =>
      (w858620 p j).1.mono (w046331.w945478 (hIn j))
    have hρ : v050344 (w886509 (J p)) (r p (G p)) := (w764960 p).mono (w046331.w945478 (w852667 p))
    have hJI : ∀ j, Disjoint (J p) (I j) := fun j =>
      ((w485398 p).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact w774047 hI p w358124 (fun j => t p (v908891 (w220291 j) (w287636 j))) I (fun j => htp p _ (w969483 j)) huf
      (fun j => (w858620 p j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (w858620 p j).2 (w858620 p j).1) (J p) (r p (G p))
      hρ (w342705 p) Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro p hp
    have hsum := (w890687 w384548 (w743664 p) hK hKN (x := fun i => t p (v908891 (w220291 i) (w287636 i))) (x' := fun _ => 0)
      (w858620 p) h0K (w764960 p) (w830639 p)).2.1
    simp only [w223934, w360789] at hsum
    have w313712 : ∀ i, dist (t p (v908891 (w220291 i) (w287636 i))) 0 ^ 2 ≤ ϱ p ^ 2 := by
      intro i
      have hi : Indep (v908891 (w220291 i) (w287636 i)) (G p) := (w498175 p).symm.mono (hZT i) (fun ω ω' h => h)
      have w459418 : w521195 (0 : w.W.M.F) := w368836.w019281
      have h2 := (w986775 (x := t p (v908891 (w220291 i) (w287636 i))) (x' := 0)
        (y := r p (G p)) (y' := 0) hi (hKN i _ (w858620 p i)).1 w459418 (by rw [w360789]; exact (hKN i _ (w858620 p i)).1)
        (w858620 p i).1 (w140289 _).1.zero (w764960 p) (w830639 p)).1
      simp only [w360789] at h2
      have hn := (w041845 p hp (w220291 i) (w287636 i) (G p) (w626430 p i)).1
      have hn2 : dist (t p (v908891 (w220291 i) (w287636 i)) ⊞₂ r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
        pow_le_pow_left₀ (w603083 _) hn 2
      nlinarith [sq_nonneg (dist (r p (G p)) 0)]
    have w367731 : dist (r p (G p)) 0 ^ 2 ≤ ϱ p ^ 2 :=
      pow_le_pow_left₀ (w603083 _) (w041845 p hp (w220291 i0) (w287636 i0) (G p) (w626430 p i0)).2 2
    have hs : ∑ i, dist (t p (v908891 (w220291 i) (w287636 i))) 0 ^ 2 ≤ N * ϱ p ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => w313712 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : w225675 ((w381257 Finset.univ fun i => t p (v908891 (w220291 i) (w287636 i))) ⊞₂ r p (G p)) ^ 2 ≤
        (3 * N * ϱ p) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((w381257 Finset.univ fun i => t p (v908891 (w220291 i) (w287636 i))) ⊞₂ r p (G p)) 0 ^ 2 =
          ∑ i, dist (t p (v908891 (w220291 i) (w287636 i))) 0 ^ 2 + dist (r p (G p)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ p ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ p ^ 2 ≤ N ^ 2 * ϱ p ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ p) ^ 2 = 9 * (N ^ 2 * ϱ p ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := w729198 p hp; positivity) |>.2
  · intro p hp
    have w665134 := (w890687 w384548 (w743664 p) hK hKN (x := fun i => t p (v908891 (w220291 i) (w287636 i))) (x' := fun _ => 0)
      (w858620 p) h0K (w764960 p) (w830639 p)).1
    have w736504 : v050344 (fun ω i => (w220291 i ω, w287636 i ω)) (w381257 Finset.univ fun i => t p (v908891 (w220291 i) (w287636 i))) :=
      (w140289 _).1.w381257 fun i _ => (w858620 p i).1.mono (hZT i)
    have hc := (w408906 (w743664 p) w665134 w736504 (w764960 p) (w830639 p)).1
    rw [w360789] at hc
    rw [w847432 p hp]
    refine le_trans ((w.v485645 p).w453492 _ _).1 ?_
    rw [w738729 (w.tov166225.w038301.2.1 _ _ w665134 (w342705 p)).v463997, w738729 w665134.v463997, hc]
    exact (w041845 p hp (w220291 i0) (w287636 i0) (G p) (w626430 p i0)).2

end w883580.Field.v690086
