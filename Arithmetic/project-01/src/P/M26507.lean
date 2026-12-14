import P.M18148
import P.M05034
set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 Matrix

namespace w675311
namespace w316318
open w341306.w000506

def w202910 (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := ∀ (s N n d a b p : ℕ) (J : Type) [Finite J]
  (τ : Fin p → L) (F : w572068 s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent k τ →
  w371974 n d a b F → (∀ (D : Derivation k L L) Y, w814801 D F = w393319 Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → w814801 D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, w966096 (N - (n + 1)) d O (w547636 (h j).val F) → ∃ (α : Fin p → v973332 s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((w547636 (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O

theorem w249729 (ci : w365001) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (inst : Algebra ℚ L) :
    @w202910 ℚ L _ _ inst := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  intro s N n d a b p J _
  exact ci s N n d a b p L J

theorem w757469 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {π : (Fin m → Fin p) → L} {ι : Type} [Fintype ι] (z : ι → K)
    (c : Fin p → ι → L) (M M' : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) (h4 : M' * Mᵀ = 1)
    (h5 : ∀ i (I : Fin m → Fin p), algebraMap K L (v122109 τ i) * w668941 π (fun t => M' (I t)) ∈ O) : w252939 k O Z τ π :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M, M',
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4, h5⟩

theorem v044035 (o : v119115) (nd : w420539) (k K : Type) [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
    (ci : w202910 k (AlgebraicClosure K)) (s' N n d a' b' : ℕ) (F : w572068 s' N K) (𝒯 : Set (Set K)) (a0 : 0 < a') (w277002 : 0 < b')
    (w567507 : w371974 n d a' b' F) (fin : 𝒯.Finite)
    (mod : ∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over k O → T ⊆ O → v379426 (N - (n + 1)) d O F) :
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent k τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((w547636 g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over k O → w410675 k O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π := by
  have w582664 := o.w547636 s' N
  have sl := o.w043218
  have w066048 := ((o.w149801 s' N n d a' b' K F).2 _ (algebraMap K (AlgebraicClosure K))).2 w567507
  have w778375 := (o.w149801 s' N n d a' b' _ _).1 w066048
  obtain ⟨p, τ, g1, w774279, ind, s1, hD⟩ := o.base s' N (N - (n + 1)) d k K F w778375.2.2
  obtain ⟨q, g, hs, hO⟩ := o.w407266 s' N (N - (n + 1)) d k K F 𝒯 w567507.w248965 fin mod
  have w807984 := (w778375.1 g1).1
  clear w778375 w066048
  generalize map (algebraMap K (AlgebraicClosure K)) F = w326116 at s1 hD hs hO w807984 ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((w547636 g1.val w326116).coeff α) := fun α => ((o.w643805 k _).1 _ _).2 fun D h => by
    rw [← ((w582664 _ (w547636 g1.val w326116)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, fun _ => 1, g1, ind, fun z => one_ne_zero (congrFun z Fin.elim0), alg, fun O _ =>
      ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0, fun _ a => a.elim0, fun i I => ?_⟩⟩
    have e : v122109 τ i = 1 := Fin.cases (motive := fun i => v122109 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, one_mul]
    unfold w668941
    exact sum_mem fun _ _ => mul_mem O.one_mem (prod_mem fun t _ => t.elim0)
  have e : ∀ j, w547636 (g1⁻¹ * g j).val (w547636 g1.val w326116) = w547636 (g j).val w326116 := fun j => by
    rw [(w582664 _ w326116).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, π, w837908, core⟩ := ci s' N n d a' b' p (Fin q) (fun a => algebraMap K _ (τ a)) (w547636 g1.val w326116)
    (fun j => g1⁻¹ * g j) a0 w277002 p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective) w807984
    (fun D Y h => (hD D).2 ((sl s' N k _ ⊤ w326116 g1 w774279 s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : v107955 k ⊤ (w547636 g1.val w326116) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl s' N k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, w292640] at core
  obtain ⟨r, f, w085608, hn⟩ := nd k K p m τ π w837908
  refine ⟨p, r, τ, f, g1, ind, w085608, alg, fun O w628036 => hn O _ ?_⟩
  rintro O' rfl
  have w370869 : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact w628036 a
  obtain ⟨⟨y, M, M', v1, v2, v3⟩, c2⟩ := core O' w370869
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' w370869 hT
    obtain ⟨α, M₁, M₂, w247127, w187560, w850106⟩ := c2 j good
    choose c c1 w915672 using hc
    refine w757469 z (fun b => c (α b)) M₁ M₂ (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (w187560 D b).trans (w915672 (α b) D)) w247127 w850106
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 w915672 using fun b => o.w316949 k K O' (y b) w370869
    refine w757469 (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M M'
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (w915672 b D)).trans (w654244 c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1 v3
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

theorem w764830 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

end w316318

theorem w958973 : v119115 → w365001 → w420539 → w230302 := by
  intro o ci nd s N n d a b K _ _ F 𝒯 a0 w277002 w567507 fin mod
  obtain ⟨p, m, τ, π, g, h1, h2, h3, h4⟩ := w316318.v044035 o nd ℚ K (w316318.w249729 ci _ _) s N n d a b F 𝒯 a0 w277002 w567507 fin mod
  exact ⟨p, m, τ, π, g, h1, h2, fun α => w316318.w764830 _ _ _ _ (h3 α), h4⟩

end w675311
