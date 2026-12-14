import P.M27908
import P.M87987
import P.M50603

set_option autoImplicit false
noncomputable section
namespace w803620.w301416
open Filter MvPolynomial Set IntermediateField GT

section
variable {k K L ν : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Finite ν] {ξ : ν → K}

theorem w844369 (top : adjoin k (range ξ) = ⊤) : v021549 k K := ⟨(finite_range ξ).toFinset, by rw [Finite.coe_toFinset]; exact top⟩

theorem w735673 {S : Set L} (h : adjoin k S = ⊤) : Algebra.IsAlgebraic (adjoin k S) L :=
  ⟨fun z => isAlgebraic_algebraMap (⟨z, h.ge trivial⟩ : adjoin k S)⟩

theorem v939934 [CharZero k] (sub : w803620.w456900) {η : ν → L} (t : adjoin k (range ξ) = ⊤) (t' : adjoin k (range η) = ⊤)
    (h : ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ aeval η P = 0) (g : w909576 k K) : w909576 k L := by
  obtain ⟨j, rfl⟩ := hom t h
  exact sub k k L K j g (w844369 t') (w735673 (top_le_iff.1 (t'.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range _ _)))))

omit [Finite ν] in
theorem w635750 (ξ : ν → K) (P : MvPolynomial ν k) :
    aeval (fun i => (⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range ξ))) P = 0 ↔ aeval ξ P = 0 :=
  (w331700 (adjoin k (range ξ)).val (fun i => ⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩) P).symm

theorem w788334 [CharZero k] (sub : w803620.w456900) (t : adjoin k (range ξ) = ⊤) : w909576 k (adjoin k (range ξ)) ↔ w909576 k K :=
  ⟨v939934 sub (w903254 ξ) t (w635750 ξ), v939934 sub t (w903254 ξ) fun P => (w635750 ξ P).symm⟩

def w063846 (S : Set (MvPolynomial ν k)) (g : Prop) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ν → L), adjoin k (range ξ) = ⊤ ∧ w997872 S ξ ∧ (w909576 k L ↔ g)

variable {S : Set (MvPolynomial ν k)} {g g' : Prop}

omit [Finite ν] in
theorem w997872.v409239 (h : w997872 S ξ) (e : w909576 k (adjoin k (range ξ)) ↔ g) : w063846 S g :=
  ⟨_, _, _, _, w903254 ξ, fun P => (w635750 ξ P).trans (h P), e⟩

theorem w063846.v584265 [CharZero k] (sub : w803620.w456900) (a : w063846 S g) (b : w063846 S g') : g ↔ g' := by
  obtain ⟨K, _, _, ξ, t, p, e⟩ := a
  obtain ⟨L, _, _, η, t', p', e'⟩ := b
  exact e.symm.trans (Iff.trans ⟨v939934 sub t t' fun P => (p P).trans (p' P).symm, v939934 sub t' t fun P => (p' P).trans (p P).symm⟩ e')

variable [CharZero k] [IsAlgClosed k] (sub : w803620.w456900) (down : w803620.w825979) (w401430 : w803620.w357598) (F : Type) [Field F] [Algebra k F] [IsAlgClosed F]
include sub down w401430

theorem w063846.ext (a : w063846 S g) : w063846 (MvPolynomial.map (algebraMap k F) '' S) g := by
  obtain ⟨K, _, _, ξ, top, p, e⟩ := a
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K (w844369 top) F
  have le : adjoin k (range ξ) ≤ ((adjoin F (range (j ∘ ξ))).restrictScalars k).comap j :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin F (range (j ∘ ξ)) ⟨i, rfl⟩)
  have t' : adjoin F (range (j ∘ ξ)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => le (top.ge trivial))))
  exact ⟨L, _, _, j ∘ ξ, t', p.ext j (w401430.1 k F L K j (w844369 top) w281695 fr).2.1,
    Iff.trans ⟨down k F L K j (w844369 top) fr, fun g => sub k F L K j g (w844369 t') (w735673 fr.1)⟩ e⟩

theorem w063846.v163401 (a : w063846 (MvPolynomial.map (algebraMap k F) '' S) g) : w063846 S g := by
  obtain ⟨L, _, _, ξ, -, p, -⟩ := id a
  let := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq' rfl
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact p.v163401.v409239 (((p.v163401.v409239 Iff.rfl).ext sub down w401430 F).v584265 sub a)
end

section
variable {Q k k' ι ν : Type} [Field Q] [CharZero Q] [Field k] [Field k'] [Algebra Q k] [Algebra Q k'] [IsAlgClosed k] [IsAlgClosed k'] [Finite ν]
  {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} (sub : w803620.w456900) (down : w803620.w825979) (w401430 : w803620.w357598)
include sub down w401430

theorem v791119 (φ : k →ₐ[Q] k') (z : ι → k) : w063846 (v034202 (φ ∘ z) '' T) g ↔ w063846 (v034202 z '' T) g := by
  let := (φ : k →+* k').toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have e : v034202 (φ ∘ z) '' T = MvPolynomial.map (algebraMap k k') '' (v034202 z '' T) := by
    rw [image_image]
    exact image_congr fun A _ => (w746789 φ z A).symm
  rw [e]
  exact ⟨w063846.v163401 sub down w401430 k', w063846.ext sub down w401430 k'⟩

theorem v308409 {c : ι → k} {c' : ι → k'} (h : ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0) (a : w063846 (v034202 c '' T) g) :
    w063846 (v034202 c' '' T) g := by
  obtain ⟨M, _, _, _, z, φ, φ', rfl, rfl⟩ := v927822 h
  exact (v791119 sub down w401430 φ' z).2 ((v791119 sub down w401430 φ z).1 a)
end

theorem low (w676138 : w803620.w846000) (model : w803620.w811516) (cert : w803620.w870198) {k F G E σ κ : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : w977758 π) (w570789 : w977758 ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Finite σ] [Fintype κ]
    {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (top : ∀ n, adjoin k (range (ξ n)) = ⊤) {e : κ → σ}
    (b : IsTranscendenceBasis F (y ∘ e)) (tb : ∀ᶠ n in hyperfilter ℕ, IsTranscendenceBasis k (ξ n ∘ e)) (g : w909576 F E) :
    ∃ n, w909576 k (B n) := by
  classical
  obtain ⟨D, hD, -⟩ := (w676138 F E g.1 κ _ b).1
  obtain ⟨M, x, θ, m, N, w457948⟩ := model F E g.1 κ _ D hD g
  have this (n) : ∃ D' : κ → Derivation k (B n) (B n), IsTranscendenceBasis k (ξ n ∘ e) → w387038 (ξ n ∘ e) D' := by
    by_cases c : IsTranscendenceBasis k (ξ n ∘ e)
    · exact (w676138 k (B n) (w844369 (top n)) κ _ c).1.exists.imp fun _ p _ => p
    · exact ⟨0, fun p => (c p).elim⟩
  choose D' hD' using this
  have r (a) (u : E) (f) (p : ϖ f = ρ u) : ρ (D a u) = ϖ fun n => D' n a (f n) := by
    let := ρ.toAlgebra
    let := (ρ.comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E G := .of_algebraMap_eq' rfl
    choose Δ hΔ using fun a => w675950 l w570789 ρ h (fun _ => rfl) fun n => D' n a
    refine (w142994.v163401 b hD.dual (D' := Δ) (fun a c => (congrArg (Δ a) (hy (e c))).trans ((hΔ a _).trans
      (((w570789.eq _ (if a = c then 1 else 0)).2 (tb.mono fun n q => ((hD' n q).dual a c).trans ?_)).trans ?_))) a u).symm.trans
        ((congrArg (Δ a) p.symm).trans (hΔ a f))
    · split_ifs <;> rfl
    · split_ifs <;> simp
  choose x' hx using fun i => w570789.w069986 (ρ (x i))
  obtain ⟨θ', hθ⟩ := w570789.w069986 (ρ θ)
  have w986635 : w943200 ϖ ρ (v657442 F x) fun n => v657442 k fun i => x' i n :=
    ⟨_, inferInstance, x, fun n i => x' i n, rfl, fun _ => rfl, fun i => (hx i).symm⟩
  have w169351 : w943200 ϖ ρ (w850611 F (fun a => D a) x) fun n => w850611 k (fun a => D' n a) fun i => x' i n :=
    ⟨Option κ → Fin M, inferInstance, fun J => v778588 (fun a => D a) (x ∘ J), fun n J => v778588 (fun a => D' n a) ((fun i => x' i n) ∘ J), rfl,
      fun _ => rfl, fun J => w992293 ρ fun a c => by
        cases a with
        | none => exact (hx _).symm
        | some a => exact r a _ _ (hx _)⟩
  have c1 := w403997 l w570789 ρ h ((w943200.v122109 hθ.symm).mul (w986635.pow _)) ((w169351.pow _).mul (w986635.pow _)) w457948.cert
  have mem (a) (f) (p : a ∈ insert 1 (range (y ∘ e))) (q : ρ a = ϖ f) : ∀ᶠ n in hyperfilter ℕ, f n ∈ range fun i => x' i n := by
    obtain ⟨i, rfl⟩ := w457948.mem p
    exact ((w570789.eq _ _).1 ((hx i).trans q)).mono fun n z => ⟨i, z⟩
  have c2 := mem 1 1 (.inl rfl) ((map_one ρ).trans (map_one ϖ).symm)
  have w915672 := eventually_all.2 fun a => mem _ _ (.inr ⟨a, rfl⟩) (hy (e a))
  have w905775 := eventually_all.2 fun i => w058326 l w570789 ρ h (ξ := fun n i => x' i n) (fun i => (hx i).symm) (w457948.top.ge trivial) (hy i)
  have w383179 := Ultrafilter.eventually_not.2 fun z => w457948.ne ((map_eq_zero ρ).1 (hθ.symm.trans ((w570789.ker θ').2 z)))
  obtain ⟨n, ⟨p0, p1, p2⟩, w042049, w182631, w682313⟩ := ((tb.and (c1.and c2)).and (w915672.and (w905775.and w383179))).exists
  exact ⟨n, (cert k (B n) (w844369 (top n)) κ _ (D' n) (hD' n p0) M (fun i => x' i n) (θ' n) m N ⟨insert_subset p2 (range_subset_iff.2 w042049),
    top_le_iff.1 ((top n).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 w182631))), w682313, w457948.pos, p1⟩).1⟩

theorem v054060 (w676138 : w803620.w846000) (sub : w803620.w456900) (model : w803620.w811516) (cert : w803620.w870198) (w002935 : w803620.w128749) {Q k ι ν : Type} [Field Q] [CharZero Q] [Field k]
    [Algebra Q k] [IsAlgClosed k] [Finite ι] [Fintype ν] {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} {c : ℕ → ι → k}
    (a : ∀ n, w063846 (v034202 (c n) '' T) g) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra Q F) (z : ι → F),
      (∀ P : MvPolynomial ι Q, aeval z P = 0 ↔ ∀ᶠ n in hyperfilter ℕ, aeval (c n) P = 0) ∧ w063846 (v034202 z '' T) g := by
  choose B w953869 w158012 ξ top gp e using a
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, w570789, h, hk, hy, t⟩ := w313267 k ξ
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨_, hq⟩ : ∃ _ : Algebra Q F, ∀ r, algebraMap Q F r = π fun _ => algebraMap Q k r :=
    ⟨((algebraMap k F).comp (algebraMap Q k)).toAlgebra, fun r => hk _⟩
  obtain ⟨p, pt⟩ := w457789 l w570789 ρ h hq hy gp
  obtain ⟨κ, _, u, -, b⟩ := w909611 t
  exact ⟨F, _, l.v417229, _, fun i => π fun n => c n i, l.w418405 (RingHom.id F) (γ := algebraMap Q F) (g := fun _ => algebraMap Q k) hq
    (z := c) (y := fun i => π fun n => c n i) fun _ => rfl, E, _, _, y, t, p,
    fun q => (low w676138 model cert l w570789 ρ h hy top b (w045520 l w570789 ρ h hy top pt b) q).elim fun n => (e n).1,
    fun q => (w788334 sub t).1 (w448990 sub w002935 l w570789 ρ h hk hy pt id (fun _ => rfl) fun n => (w788334 sub (top n)).2 ((e n).2 q))⟩

theorem v189870 : w803620.w901695 := by
  intro w676138 sub down w401430 model cert w002935 _ ι ν _ _ T p hp
  by_contra H
  obtain ⟨s, s0, hs⟩ := v111333 p hp
  obtain ⟨M, _, _, _, hM⟩ := w317477 ℚ ι
  have key (g : Prop) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℚ F) (z : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval z P = 0 ↔ P ∈ p) ∧ w063846 (v034202 z '' T) ¬ g := by
    have this (n) : ∃ c : ι → M, (∀ P ∈ p, aeval c P = 0) ∧ aeval c (s n) ≠ 0 ∧ w063846 (v034202 c '' T) ¬ g := by
      by_contra z
      refine H ⟨s n, s0 n, g, fun k _ _ _ c c1 c2 L _ _ ξ hξ => by_contra fun w => ?_⟩
      obtain ⟨c', e⟩ := hM k c
      refine z ⟨c', fun P m => (e P).1 (c1 P m), mt (e _).2 c2, v308409 sub down w401430 e (w997872.v409239 (ξ := ξ) (fun P => (hξ P).trans ?_)
        (iff_not_comm.1 (not_iff.1 w).symm))⟩
      simp only [forall_mem_image, w902159]
      exact forall_congr' fun x => ⟨fun a b => a fun A m => b m, fun a b => a fun A m => b A m⟩
    choose c c1 c2 w915672 using this
    obtain ⟨F, _, _, _, z, w617143, w020316⟩ := v054060 w676138 sub model cert w002935 w915672
    refine ⟨F, inferInstance, inferInstance, inferInstance, z, fun P => (w617143 P).trans ⟨fun a => by_contra fun w => ?_, fun m => .of_forall fun n => c1 n P m⟩, w020316⟩
    obtain ⟨m, hm⟩ := hs P w
    obtain ⟨n, q, r⟩ := (a.and (w053006 m)).exists
    obtain ⟨R, e⟩ := hm n r
    exact c2 n (by rw [e, map_mul, q, zero_mul])
  obtain ⟨F, _, _, _, z, w617143, w020316⟩ := key True
  obtain ⟨F', _, _, _, z', w247127, w187560⟩ := key False
  have := charZero_of_injective_algebraMap (algebraMap ℚ F').injective
  exact ((v308409 sub down w401430 (fun P => (w617143 P).trans (w247127 P).symm) w020316).v584265 sub w187560).2 not_false trivial

end w803620.w301416
