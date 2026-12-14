module
public import P.M02900

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w062986
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {N : ℝ}

theorem w408990 {I : v174850 dep} (hI : N ≤ v957260 p 1 I) (Q : w722469 p dep K N) : D p K I Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨b, hb, hab⟩ := w166669 ha
  refine (w516864.1 Q.2 b hb).not_ge (hI.trans ?_)
  rw [w275957 1 b, hab, ← w466836, ← w275957, w763942]
  exact le_add_of_nonneg_left (w073840 (fun _ => zero_le_one) a)

theorem w240040 {I : v174850 dep} {l : ι} (h : p ^ dep l ≤ w731930 p I l) : (p : ℝ) ≤ v957260 p 1 I := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : (p : ℝ) ^ dep l ≤ w731930 p I l := by exact_mod_cast h
  simp only [w723958, Pi.one_apply, one_mul]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => by positivity) (Finset.mem_univ l))
  rw [le_div_iff₀ (pow_pos hp _)]
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : v129527 A dep} {ν : ι → ℕ → A}

theorem w504471 (h : w190906 p T) (hν : ∀ l i, ν l i ∈ w322549 p K T (Pi.single l (p ^ i)))
    (hT : v897839 p K ν T) (ε : A →ₗ[K] w461399 p dep K N) (hε : ∀ I, ε (T.coeff I) = v325187 p K N I)
    (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : v174850 dep | S (w775321 p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      w181772 p dep K N (restrictSupport K {a : v174850 dep | ¬ S (w731930 p a)}) := by
  rw [w863590]
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.span_le.2 ?_ : w322549 p K T (w775321 p a) ≤
      (Submodule.span K (v325187 p K N '' {I : v174850 dep | ¬ S (w731930 p I)}ᶜ)).comap ε)
      (w024724 h hν a)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨I, fun hn => hn (hI ▸ ha), (hε I).symm⟩)
  · rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, w683984⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a (ha : w775321 p a = w731930 p I) => ?_) hφ, ?_⟩
    · show S (w775321 p a)
      exact ha ▸ not_not.1 hI
    · rw [LinearMap.comp_apply, w683984, hε]
end image

variable (p K N) in
def w312937 : Module.End K (w722469 p dep K N) →ₗ[K] w461399 p dep K N := LinearMap.llcomp K _ _ _ (v325187 p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w811174 (u u' : Module.End K (w722469 p dep K N)) :
    w312937 p K N (u * u') = u'.dualMap (w312937 p K N u) := rfl

theorem w247468 [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : w653020 p c) (hN : N ≤ p) :
    ∃ π : v129527 K dep →ₗ[K] w461399 p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : v174850 dep | S (w775321 p a)}).map π =
        w181772 p dep K N (restrictSupport K {a : v174850 dep | ¬ S (w731930 p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (v129527 K dep)), B.map π = w181772 p dep K N M →
        (B.map (LinearMap.mulLeft K (w888348 p dep c K z))).map π =
          w181772 p dep K N (M.comap (v159054 dep K (w664217 p K z)).toLinearMap) := by
  obtain ⟨t, ht, w250137, w592256⟩ := w160280 (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, w860469, w107972⟩ := ht.v343950
  have w840784 : (p : A) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap K A) (CharP.cast_eq_zero K p)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have w579418 : ∀ I l i, dep l ≤ i → p ^ i ≤ w731930 p I l → T.coeff I = 0 := fun I l i hi hle => by
    have w795580 := hN.trans (w240040 ((Nat.pow_le_pow_right hp1 hi).trans hle))
    refine hf ((w860469 I).trans ((LinearMap.ext fun Q => Subtype.ext ?_).trans (map_zero f).symm))
    exact (w250137 I Q).trans (w408990 w795580 Q)
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, w728137⟩ := hT.w211147 hc K (Finset.univ.sup dep) fun I l => w579418 I l _ (hM l)
  have w221587 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    have hbot : w322549 p K T (Pi.single l (p ^ i)) = ⊥ := Submodule.span_eq_bot.2
      fun _ ⟨I, hI, e⟩ => e.trans (w579418 I l i hi (by simp [hI]))
    simpa [hbot] using hν l i
  have hgr : v897839 p K ν T := w728137 ▸ w375384 w840784 w221587 _
  have hε : ∀ I, ((w312937 p K N).comp f.toLinearMap) (T.coeff I) = v325187 p K N I := by
    intro I
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, w860469, w431219,
      ← w797683 (p := p) I (Q : v129527 K dep), ← w250137]
    rfl
  refine ⟨_, w504471 hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (w888348 p dep c K z)) = val t (w664217 p K z) := by
    rw [w056355 hc.zero w221587 hM, ← w728137, ← w107972, w300491.w117707]
  have hinv : ∀ y y' : w300491 p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q =>
    Subtype.ext (by rw [w592256, w592256, ← w150186, hy, w540329]; rfl)
  rw [← w475245 (w592256 (w664217 p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    mul_comm (w888348 p dep c K z) φ, map_mul, he, w811174]

end w357961.w560388.w846893.w062986
