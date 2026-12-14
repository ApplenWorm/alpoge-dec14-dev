module
public import P.M25134
public import P.M62924

noncomputable section

namespace w439130.v875870.w694976
open AlgebraicGeometry w439130.V.w052580 w667230 Cardinal

variable {k : Type} [Field k] (V : w596018 k)

private def w526929 (x : V.X) : Fin (V.M + 1) := (V.w531633 x).choose

private theorem w970403 (x : V.X) : x ∈ (V.w667821 (w526929 V x)).1 :=
  (V.w531633 x).choose_spec

private theorem w380932 {x : V.X} {a b : Fin (V.M + 1)} (ha : x ∈ (V.w667821 a).1)
    (hb : x ∈ (V.w667821 b).1) :
    w667230.w784698 (V := w937455 V) x (V.coord a / V.coord b) := by
  refine ⟨div_ne_zero (V.w979042 a) (V.w979042 b), (V.w483615 b x).1 hb a, ?_⟩
  rw [inv_div]
  exact (V.w483615 a x).1 ha b

private def w354158 : (w937455 V).v211053 where
  eqn x := V.coord 0 / V.coord (w526929 V x)
  locally x := ⟨(V.w667821 (w526929 V x)).1, w970403 V x, fun y hy => by
    rw [div_div_div_cancel_left' _ _ (V.w979042 0)]
    exact w380932 V (w970403 V y) hy⟩

private theorem w611909 : w941913 V (w354158 V) := by
  intro b x hx
  change w667230.w784698 (V := w937455 V) x
    (V.coord 0 / V.coord b / (V.coord 0 / V.coord (w526929 V x)))
  rw [div_div_div_cancel_left' _ _ (V.w979042 0)]
  exact w380932 V (w970403 V x) hx

private theorem w888688 (i : Fin (V.M + 1)) :
    (w354158 V).w884518 1 (V.coord i / V.coord 0) := by
  intro x
  change w078076 x (V.coord i / V.coord 0 * (V.coord 0 / V.coord (w526929 V x)) ^ 1)
  rw [pow_one, div_mul_div_cancel₀ (V.w979042 0)]
  exact (V.w483615 _ x).1 (w970403 V x) i

private theorem w284281 : genericPoint V.X ∈ (V.w667821 0).1 :=
  (V.w483615 0 _).2 fun _ => w760595 _

private theorem v248178 (hS : w138085) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord 0)) V.K := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hb, hba⟩ := hS k (w937455 V) (V.w667821 0) (genericPoint V.X) f
    (w284281 V) (w760595 f)
  have ha' := (V.w663707 0 a).1 fun y hy => (hab y hy).1
  have hb' := (V.w663707 0 b).1 fun y hy => (hab y hy).2
  refine ⟨Polynomial.C ⟨b, hb'⟩ * Polynomial.X - Polynomial.C ⟨a, ha'⟩, fun h => hb.1 ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simpa using congrArg Subtype.val h1
  · simp [hba]

private theorem w246855 [NumberField k] (hS : w138085)
    (hA : w572412) : ∃ τ : Fin V.dim → V.K, AlgebraicIndependent k τ ∧
      ∀ l, ∃ i, τ l = V.coord i / V.coord 0 := by
  have := v248178 V hS
  have : FaithfulSMul k V.K :=
    (faithfulSMul_iff_algebraMap_injective k V.K).2 (algebraMap k V.K).injective
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := k)
    (Set.range fun i => V.coord i / V.coord 0)
  obtain ⟨q, s, 𝒜, -, -⟩ := hA k (w937455 V) Empty Empty.elim
  have hτ : AlgebraicIndependent k (𝒜.t 0 ∘ 𝒜.base) := 𝒜.independent.extendScalars k
  have hle : #(Fin V.dim) ≤ #t := hτ.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  refine ⟨fun l => (e l : V.K), ht.1.comp e e.injective, fun l => ?_⟩
  obtain ⟨i, hi⟩ := w082701 (e l).2
  exact ⟨i, hi.symm⟩

private theorem w120306 [NumberField k] (hS : w138085) (hA : w572412) :
    ∃ σ, (w354158 V).w206788 1 σ := by
  obtain ⟨τ, hτ, w925897⟩ := w246855 V hS hA
  refine ⟨Fin.cons (1 : V.K) τ, one_pos, by simp, fun l => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) l
    · have h := w888688 V 0
      rwa [div_self (V.w979042 0)] at h
    · obtain ⟨i, hi⟩ := w925897 j
      simpa [hi] using w888688 V i
  · convert hτ using 1
    funext l
    simp

end w439130.v875870.w694976

namespace w439130.v875870

public theorem w236135 : w694976 := by
  intro hS hA _ hB k _ _ V
  obtain ⟨σ, hσ⟩ := w694976.w120306 V hS hA
  exact ⟨w694976.w354158 V, w694976.w611909 V,
    hB k (w937455 V) _ 1 σ hσ⟩

end w439130.v875870
