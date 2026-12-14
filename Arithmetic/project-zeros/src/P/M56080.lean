module

public import P.M08508
public import P.M11466
public import P.M80661
public import P.M05730
public import P.M50030
public import P.M86157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

variable (w : w178017)

theorem w780291 (hI : w595660 w.A) {Γ w035071 : Type} [Fintype Γ] [Fintype w035071] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (w672854 : (w131897 → Γ) → w.A.M.F) (w913280 : Eqv w672854) (w608411 : ∀ X, w369767 X → (w672854 X).v463997 = 0)
    {R D ε' ζ : ℝ}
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
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : v746865.v001272 w.A)
    (w847432 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).v885041 (w381257 Finset.univ fun i => t P (v908891 (w220291 i) (w287636 i)))) :
    ∃ (y : Fin N → w.A.M.F) (x : Nat.Primes → w.A.M.F), (∀ P ∈ Ps, 0 ≤ ϱ P) ∧
      (∀ i, IsRat w.d (y i) R D) ∧
      dist (w381257 Finset.univ y) (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ε' ∧
      w225675 (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ζ ∧ (∀ P, (x P).v463997 = 0) ∧
      (∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).v885041 (x P))) ∧
      (∀ P ∈ Ps, w225675 (x P) ≤ 3 * N * ϱ P) ∧
      (∀ P ∈ Ps, dist ((w.A.pl P).v885041 (x P)) (ν.n P) ≤ ϱ P) := by
  obtain ⟨w969483, w384548⟩ := (w834876 (E := fun i => v908891 (w220291 i) (w287636 i))).mp hU
  obtain ⟨y, hyR, w590547, hyb, hyo⟩ := w599260 w w672854 w913280 w608411 hy₀ hN w220291 w287636 hU I hIn hId
  classical
  choose G J w485398 w690464 w419380 using fun P => w945056 (Θ P) (Finset.univ.biUnion I)
  have w852667 : ∀ P, DependsOn (G P) (J P : Set v642603) := fun P => w063112.w963161 (w419380 P)
  have w806241 : DependsOn (fun ω i => (w220291 i ω, w287636 i ω)) ((Finset.univ.biUnion I : Finset v642603) : Set v642603) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have w498175 : ∀ P, Indep (G P) fun ω i => (w220291 i ω, w287636 i ω) := fun P =>
    w188743 (w852667 P) w806241 (w485398 P).symm
  have w626430 : ∀ P i, w369767 (v908891 (v908891 (w220291 i) (w287636 i)) (G P)) := fun P i =>
    w250976.mpr ⟨w969483 i, w690464 P, ((w498175 P).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have w729198 : ∀ P ∈ Ps, 0 ≤ ϱ P := by
    intro P hP
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (w603083 _) (w041845 P hP (w220291 i0) (w287636 i0) (G P) (w626430 P i0)).2
  have hZT : ∀ α, w704569 (v908891 (w220291 α) (w287636 α)) (fun ω i => (w220291 i ω, w287636 i ω)) := fun α ω ω' h => congrFun h α
  have w743664 : ∀ P, Indep (fun ω α => v908891 (w220291 α) (w287636 α) ω) (G P) := fun P => (w498175 P).symm
  let K : Fin N → Set w.A.M.F := fun α => {u | v050344 (v908891 (w220291 α) (w287636 α)) u ∧ u.v463997 = 0}
  have hK : ∀ α, w848504 (K α) := fun α =>
    ⟨⟨(w140289 _).1.zero, w560912.w745794⟩, fun c u hu => ⟨(w140289 _).1.smul c u hu.1, by
      rw [w560912.w064075, hu.2, mul_zero]⟩, fun u hu v w573381 => ⟨(w140289 _).1.box u hu.1 v w573381.1, by
      rw [w560912.w115079, hu.2, w573381.2, add_zero]⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, w521195 u ∧ v050344 (v908891 (w220291 α) (w287636 α)) u := fun α u hu => ⟨w518011 hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.A.M.F) ∈ K α := fun α => (hK α).zero
  have w858620 : ∀ P α, t P (v908891 (w220291 α) (w287636 α)) ∈ K α := fun P α =>
    ⟨(ht P).eqv.v062926 (w969483 α), ((ht P).w252960 _ (w969483 α)).v463997⟩
  have w791419 : ∀ α, w672854 (w220291 α) ∈ K α := fun α =>
    ⟨(w913280.v062926 (w250976.mp (w969483 α)).1).mono (fun ω ω' h => congrArg Prod.fst h), w608411 _ (w250976.mp (w969483 α)).1⟩
  have w223934 : w381257 (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.A.M.F)) = 0 := w352282.w131576 fun _ _ => rfl
  have w764960 : ∀ P, v050344 (G P) (r P (G P)) := fun P => (hr P).v062926 (w690464 P)
  have w342705 : ∀ P, (r P (G P)).v463997 = 0 := fun P => hr0 P (G P) (w690464 P)
  have w830639 : ∀ P, v050344 (G P) (0 : w.A.M.F) := fun P => (w140289 _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have w396909 : 0 ≤ ζ := le_trans (w603083 _) (hζ _ (w250976.mp (w969483 i0)).1)
  have hb : w225675 (w381257 Finset.univ fun i => w672854 (w220291 i)) ≤ √N * ζ := by
    have w260135 : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h := (w890687 w384548 (w743664 w260135) hK hKN (x := fun i => w672854 (w220291 i)) (x' := fun _ => 0) w791419 h0K (w830639 w260135)
      (w830639 w260135)).2.1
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
  refine ⟨y, fun P => (w381257 Finset.univ fun i => t P (v908891 (w220291 i) (w287636 i))) ⊞₂ r P (G P), w729198, hyR, hyb, hb,
    ?_, ?_, ?_, ?_⟩
  · intro P
    have := (w890687 w384548 (w743664 P) hK hKN (x := fun i => t P (v908891 (w220291 i) (w287636 i))) (x' := fun _ => 0)
      (w858620 P) h0K (w764960 P) (w830639 P)).1
    rw [w560912.w115079, this.v463997, w342705, add_zero]
  · intro P hP i
    have w358124 : (y i).v463997 = 0 := (hyR i).mean
    have w180707 : (w672854 (w220291 i)).v463997 = 0 := w608411 _ (w250976.mp (w969483 i)).1
    have w797009 : (t P (v908891 (w220291 i) (w287636 i)) ⊞₂ r P (G P)).v463997 = 0 := by
      rw [w560912.w115079, (w858620 P i).2, w342705, add_zero]
    have hlip := w157526 (w.A.pl P) w358124 w180707 (((w.A.pl P).w453492
      (t P (v908891 (w220291 i) (w287636 i)) ⊞₂ r P (G P)) 0).2.1)
    rw [(w.A.pl P).w128974, w738729 w797009] at hlip
    have hn := (w041845 P hP (w220291 i) (w287636 i) (G P) (w626430 P i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (w590547 i)
    have hm : dist (y i) (w672854 (w220291 i)) * w225675 (t P (v908891 (w220291 i) (w287636 i)) ⊞₂ r P (G P)) ≤ ε' * ϱ P :=
      mul_le_mul (w590547 i) hn (w603083 _) hε
    have hg := hγ P hP (w220291 i) (w287636 i) (G P) (w626430 P i)
    have h1 : γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).v885041 (t P (v908891 (w220291 i) (w287636 i)) ⊞₂ r P (G P))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, v050344 (w886509 (I j)) (t P (v908891 (w220291 j) (w287636 j))) := fun j =>
      (w858620 P j).1.mono (w046331.w945478 (hIn j))
    have hρ : v050344 (w886509 (J P)) (r P (G P)) := (w764960 P).mono (w046331.w945478 (w852667 P))
    have hJI : ∀ j, Disjoint (J P) (I j) := fun j =>
      ((w485398 P).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact w774047 hI P w358124 (fun j => t P (v908891 (w220291 j) (w287636 j))) I (fun j => htp P _ (w969483 j)) huf
      (fun j => (w858620 P j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (w858620 P j).1) (J P) (r P (G P)) hρ (w342705 P)
      Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro P hP
    have hsum := (w890687 w384548 (w743664 P) hK hKN (x := fun i => t P (v908891 (w220291 i) (w287636 i))) (x' := fun _ => 0)
      (w858620 P) h0K (w764960 P) (w830639 P)).2.1
    simp only [w223934, w360789] at hsum
    have w313712 : ∀ i, dist (t P (v908891 (w220291 i) (w287636 i))) 0 ^ 2 ≤ ϱ P ^ 2 := by
      intro i
      have hi : Indep (v908891 (w220291 i) (w287636 i)) (G P) := (w498175 P).symm.mono (hZT i) (fun ω ω' h => h)
      have w459418 : w521195 (0 : w.A.M.F) := w518011 w560912.w745794
      have h2 := (w986775 (x := t P (v908891 (w220291 i) (w287636 i))) (x' := 0)
        (y := r P (G P)) (y' := 0) hi (hKN i _ (w858620 P i)).1 w459418 (by rw [w360789]; exact (hKN i _ (w858620 P i)).1)
        (w858620 P i).1 (w140289 _).1.zero (w764960 P) (w830639 P)).1
      simp only [w360789] at h2
      have hn := (w041845 P hP (w220291 i) (w287636 i) (G P) (w626430 P i)).1
      have hn2 : dist (t P (v908891 (w220291 i) (w287636 i)) ⊞₂ r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
        pow_le_pow_left₀ (w603083 _) hn 2
      nlinarith [sq_nonneg (dist (r P (G P)) 0)]
    have w367731 : dist (r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
      pow_le_pow_left₀ (w603083 _) (w041845 P hP (w220291 i0) (w287636 i0) (G P) (w626430 P i0)).2 2
    have hs : ∑ i, dist (t P (v908891 (w220291 i) (w287636 i))) 0 ^ 2 ≤ N * ϱ P ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => w313712 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : w225675 ((w381257 Finset.univ fun i => t P (v908891 (w220291 i) (w287636 i))) ⊞₂ r P (G P)) ^ 2 ≤ (3 * N * ϱ P) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((w381257 Finset.univ fun i => t P (v908891 (w220291 i) (w287636 i))) ⊞₂ r P (G P)) 0 ^ 2 =
          ∑ i, dist (t P (v908891 (w220291 i) (w287636 i))) 0 ^ 2 + dist (r P (G P)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ P ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ P) ^ 2 = 9 * (N ^ 2 * ϱ P ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := w729198 P hP; positivity) |>.2
  · intro P hP
    have w665134 := (w890687 w384548 (w743664 P) hK hKN (x := fun i => t P (v908891 (w220291 i) (w287636 i))) (x' := fun _ => 0)
      (w858620 P) h0K (w764960 P) (w830639 P)).1
    have w736504 : v050344 (fun ω i => (w220291 i ω, w287636 i ω)) (w381257 Finset.univ fun i => t P (v908891 (w220291 i) (w287636 i))) :=
      (w140289 _).1.w381257 fun i _ => (w858620 P i).1.mono (hZT i)
    have hc := (w408906 (w743664 P) w665134 w736504 (w764960 P) (w830639 P)).1
    rw [w360789] at hc
    rw [w847432 P hP]
    refine le_trans ((w.A.pl P).w453492 _ _).1 ?_
    rw [w738729 (by rw [w560912.w115079, w665134.v463997, w342705, add_zero]), w738729 w665134.v463997, hc]
    exact (w041845 P hP (w220291 i0) (w287636 i0) (G P) (w626430 P i0)).2

end w883580
