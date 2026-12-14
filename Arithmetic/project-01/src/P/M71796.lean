import P.M69038
import P.M95360
import P.M50603
import P.M27706

set_option autoImplicit false
noncomputable section
namespace w803620.w232366
open IntermediateField Set Filter GT
open w803620.w013702 (v072991 v042171)
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem fin (w676138 : w846000) (w641148 : w710439) (w566004 : w164138) [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (f : v021549 k K) (h : adjoin F (range (algebraMap K L)) = ⊤)
    (e : Algebra.trdeg F L = Algebra.trdeg k K) (g : w909576 F L) : w909576 k K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, b⟩ := v072991 f
  obtain ⟨D, hD, -⟩ := (w676138 F L g.1 t _ (v042171 (j := IsScalarTower.toAlgHom k K L) h e b)).1
  obtain ⟨m, m0, a, a0, G⟩ := (w641148 F L g.1 t _ D hD t (algebraMap K L ∘ Subtype.val)).1 g
  obtain ⟨al, θ, χ, p, q⟩ := v418731 k h
  refine w566004 k K L t Empty t (algebraMap K L ∘ Subtype.val) (fun i => (D i).restrictScalars k) Subtype.val m (fun _ => Empty.elim) a ⟨w844369 g.1, b.algebraMap_comp, hD.dual⟩
    b.isAlgebraic_field al m0 a0 (fun _ => ⟨θ, χ, p, fun O o _ => q O o⟩) fun O o => ?_
  have u : ht (algebraMap K L ∘ Empty.elim) O = 1 := max_eq_left (Finset.sup_le fun i _ => i.elim)
  simp only [u, Finset.prod_const_one, mul_one]
  exact G O ⟨o.1, w700363 o.2⟩

theorem w103669 (w676138 : w846000) (w641148 : w710439) (w566004 : w164138) (w420115 : w969590) (j : K →ₐ[k] L) (w461042 : v021549 k F) (f : v021549 k K) (fr : v810589 F j) (g : w909576 F L) : w909576 k K := by
  obtain ⟨t, b⟩ := v072991 w461042
  obtain ⟨F₁, n, s, s1, s2, _⟩ := v343061 w461042 b
  obtain ⟨u, c⟩ := v072991 f
  obtain ⟨W, j₀, -, a1, a2, a3⟩ := v121055 j c (v042171 fr.1 fr.2 c).1 F₁
  have := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have h : adjoin F (range (algebraMap W L)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩)))
  exact w420115 k F₁ W K j₀ n s s1 s2 f ⟨a2, a3⟩ (fin (k := F₁) (F := F) (L := L) (K := W) w676138 w641148 w566004 (w953822 a2 f) h (fr.2.trans a3.symm) g)

theorem w536210 : w803620.w141199 := by
  intro model cert w676138 w641148 w566004 w420115 k F L _ _ _ _ _ _ _ _ K _ _ j f fr g
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨u, c⟩ := v072991 f
  have y := v042171 fr.1 fr.2 c
  obtain ⟨D, hD, -⟩ := (w676138 F L g.1 u _ y).1
  obtain ⟨M, x, θ, e, N, w457948⟩ := model F L g.1 u _ D hD g
  obtain ⟨T, hT⟩ := id f
  obtain ⟨S, s1, s2, w624511, w886459⟩ := ((eventually_all.2 fun i => w473680 k (a := x i) (fr.1.ge trivial)).and ((w473680 k (a := θ) (fr.1.ge trivial)).and
    (((eventually_all_finset T).2 fun t _ => w473680 k (a := j t) (w457948.top.ge trivial)).and (w376445 k w457948.cert)))).exists
  have w427920 := w225328 (F := k) S
  generalize adjoin k (S : Set F) = F₀ at s1 s2 w624511 w886459 w427920
  obtain ⟨W, j₀, a0, a1, a2, a3⟩ := v121055 j c y.1 F₀
  obtain ⟨x, rfl⟩ : ∃ x₀ : Fin M → W, W.val ∘ x₀ = x := ⟨fun i => ⟨x i, a0.le (s1 i)⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ w930615 : W, w930615.1 = θ := ⟨⟨θ, a0.le s2⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have y₀ := v042171 a2 a3 c
  have f₀ := w953822 a2 f
  obtain ⟨D₀, h₀, -⟩ := (w676138 F₀ W f₀ u _ y₀).1
  have r := w142994.v163401 y₀ h₀.dual (D' := fun a => (D a).restrictScalars F₀) fun a b => (congrArg (D a) (a1 b)).trans (hD.dual a b)
  refine w103669 (F := F₀) w676138 w641148 w566004 w420115 j₀ w427920 f ⟨a2, a3⟩ (cert F₀ W f₀ u _ D₀ h₀ M x θ e N ⟨fun a h => ?_,
    w413469 W x (a0.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j hT _ w624511)))), fun z => w457948.ne (congrArg Subtype.val z), w457948.pos, pull W w886459 fun J => ?_⟩).1
  · obtain ⟨i, hi⟩ := w457948.mem (a := a.1) (h.imp (congrArg Subtype.val) fun ⟨i, hi⟩ => ⟨i, (a1 _).symm.trans (congrArg Subtype.val hi)⟩)
    exact ⟨i, Subtype.ext hi⟩
  · unfold v778588
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    cases a with
    | none => rfl
    | some a => exact (r a (x (J b))).symm
end w803620.w232366
