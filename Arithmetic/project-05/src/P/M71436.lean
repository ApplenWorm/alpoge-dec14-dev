module
public import P.M45519
public import P.M57073

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w660701

private theorem w414804 {n : Type} (s : n →₀ ℕ) (l : n) : s l ≤ s.sum fun _ e => e := by
  by_cases h : l ∈ s.support
  · exact Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.1 h]

private theorem w797177 {E n : Type} [CommSemiring E] [Fintype n] (P : MvPolynomial n E) {g d : ℕ}
    (hn : Fintype.card n ≤ g) (hd : P.totalDegree ≤ d) : Fintype.card P.support ≤ (d + 1) ^ g := by
  classical
  have hle : ∀ (s : P.support) (l : n), (s : n →₀ ℕ) l < d + 1 := fun s l =>
    Nat.lt_succ_of_le (((w414804 _ l).trans (le_totalDegree s.2)).trans hd)
  have hinj : Function.Injective fun s : P.support => fun l : n =>
      (⟨(s : n →₀ ℕ) l, hle s l⟩ : Fin (d + 1)) :=
    fun s s' h => Subtype.ext (Finsupp.ext fun l => by simpa using congrArg Fin.val (congrFun h l))
  calc Fintype.card P.support ≤ Fintype.card (n → Fin (d + 1)) := Fintype.card_le_of_injective _ hinj
    _ = (d + 1) ^ Fintype.card n := by simp
    _ ≤ (d + 1) ^ g := Nat.pow_le_pow_right (by omega) hn

theorem w722959 {G : ℕ → ℕ} (hG : w767388 G) (hR : v074912.v801307 G) {E K τ : Type} [Field E] [Field K]
    [CharZero K] [Algebra E K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {d m : ℕ} (hm : m ≤ d)
    {V : Finset E} (hV : w943134 d V) (c : MvPolynomial (Fin m) E) (hc : c.totalDegree ≤ d)
    (w093242 : ∀ α, c.coeff α ∈ V) (x : Fin m → K) (hx : ∀ l, w854558 d y (x l)) :
    w854558 (G^[5] d) y (aeval x c) := by
  classical
  let u : Fin m ⊕ V → K := Sum.elim x fun t => algebraMap E K t
  let A₀ : MvPolynomial (Fin m ⊕ V) ℤ :=
    ∑ α ∈ c.support, X (Sum.inr ⟨c.coeff α, w093242 α⟩) * ∏ l, X (Sum.inl l) ^ α l
  have w107972 : aeval u A₀ = aeval x c := by
    simp only [A₀, u, map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inr, Sum.elim_inl]
    rw [aeval_def, eval₂_eq']
  have w220495 : ∀ α ∈ c.support,
      v992012 (1 + m * d) (X (Sum.inr ⟨c.coeff α, w093242 α⟩) * ∏ l, X (Sum.inl l) ^ α l : MvPolynomial (Fin m ⊕ V) ℤ) := by
    intro α hα
    have h := (w721313 (σ := Fin m ⊕ V) (Sum.inr ⟨c.coeff α, w093242 α⟩)).mul
      (v992012.v227210 (g := d) Finset.univ (fun l => (X (Sum.inl l) : MvPolynomial (Fin m ⊕ V) ℤ) ^ α l)
        fun l _ => (w766518 _ _).mono (((w414804 _ l).trans (le_totalDegree hα)).trans hc))
    simpa using h
  have hA₀ : v992012 (1 + m * d + c.support.card) A₀ := v992012.v078602 _ _ w220495
  have hsupp : c.support.card ≤ (d + 1) ^ m := by
    have := w797177 c (g := m) (by simp) hc
    rwa [Fintype.card_coe] at this
  have h1 : d + 1 ≤ G^[1] d := by simpa using hG.v269580 d
  have h2 : m ≤ G^[1] d := hm.trans (hG.w016201 1 d)
  have h3 : (d + 1) ^ m ≤ G^[2] d := hG.v049081 h1 h2
  have h4 : m * d ≤ G^[2] d := hG.v904578 h2 (hG.w016201 1 d)
  have h5 : (d + 1) ^ m + m * d ≤ G^[3] d := hG.v707039 h3 h4
  have w911673 : 1 ≤ G^[3] d := by have := hG.w877084 3 d; omega
  have w376869 : (d + 1) ^ m + m * d + 1 ≤ G^[4] d := hG.v707039 h5 w911673
  have h7 : 1 + m * d + c.support.card ≤ G^[4] d := by omega
  have hu : ∀ i, w854558 (G^[4] d) y (u i) := by
    rintro (l | ⟨t, ht⟩)
    · exact (hx l).mono (hG.w016201 4 d)
    · obtain ⟨H, hH, hb, hz⟩ := hV.2 t ht
      refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h => hH ?_,
        (hb.rename _).mono (hG.w016201 4 d), ?_⟩
      · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
      · rw [aeval_rename]
        have : ((fun o : Option τ => o.elim (u (Sum.inr ⟨t, ht⟩)) y) ∘ fun _ : Unit => (none : Option τ)) =
            algebraMap E K ∘ fun _ => t := rfl
        rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hq : w913216 (G^[4] d) u (aeval x c) :=
    ⟨A₀, 1, hA₀.mono h7, w002415 _, by simp, by rw [map_one, one_mul, w107972]⟩
  rw [Function.iterate_succ_apply']
  exact (hR { K := K, τ := τ, y := y, indep := hy } (G^[4] d) (Fin m ⊕ V)).1 u _ hu hq

end w660701

open w660701 in
theorem w228128 : w441400 := by
  intro G G' w513829 hT hC S g K _ _ _ _ Ω _ _ _ _ P o ξ T hr hP ι _ W T' w hι hind hgen η y q b w546151 w415551 w370142 hbs w379464
  classical
  have hG : w767388 G := w513829.1
  have hR : v074912.v801307 G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hg1 : 1 ≤ g := by omega
  obtain ⟨w277002, w055743⟩ : ∃ w277002, aeval w (q w277002) ≠ 0 := by
    by_contra h
    push_neg at h
    exact w415551.v915263 (by ext l; simpa using h l)
  have hqW : aeval W (q w277002) ≠ 0 := fun h => w055743 (hgen.1 _ h)
  have w218222 : ξ w277002 ≠ 0 := w473788.v294081.w440010.v915263 (E := S.E) w379464 hP.2.1 w415551 w055743
  obtain ⟨w005195, w474137⟩ : ∃ w005195 : Fin (S.r + 1) → K, w005195 = (ξ w277002)⁻¹ • ξ := ⟨_, rfl⟩
  obtain ⟨η', w018422⟩ : ∃ η' : Fin (S.r + 1) → Ω, η' = fun l => (aeval W (q w277002))⁻¹ * aeval W (q l) := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (S.r + 1) → S.E, y' = fun l => (aeval w (q w277002))⁻¹ * aeval w (q l) := ⟨_, rfl⟩
  have w966634 : P.v753664 w005195 := w474137 ▸ hP.2.1.smul (inv_ne_zero w218222)
  have w295042 : η.v753664 η' := by
    rw [w018422]
    exact w546151.smul (inv_ne_zero hqW)
  have hyy' : y.v753664 y' := by
    rw [hy']
    exact w415551.smul (inv_ne_zero w055743)
  have w191256 : w005195 w277002 = 1 := by rw [w474137, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ w218222]
  have w502804 : η' w277002 = 1 := by rw [w018422]; exact inv_mul_cancel₀ hqW
  have w656973 : y' w277002 = 1 := by rw [hy']; exact inv_mul_cancel₀ w055743
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t := (S.w588566 _).1 hP.2.2.1
  have w824554 : ∀ l, w854558 (G g) (fun t : T => ξ t) (w005195 l) := by
    intro l
    have := w192698.w872400 hR hyT ξ hP.2.2.2 (a := X l) (b := X w277002) ((w721313 l).mono hg1)
      ((w721313 w277002).mono hg1) (by simpa using w218222)
    simpa [w474137, div_eq_inv_mul] using this
  have w236722 : Fintype.card T ≤ g := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T).trans (by simpa using hr)
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ G g := by
    have := hG.v707039 (i := 0) (b := g) (x := Fintype.card (Fin (S.r + 1))) (y := Fintype.card T)
      (by simpa using hr) (by simpa using w236722)
    simpa using this
  obtain ⟨V, s, hV, -, w126071, w469651⟩ :=
    hC (G g) (Fin (S.r + 1)) T S.E K (fun t : T => ξ t) w005195 hcard hP.2.2.1 w824554
  have w336925 : ∀ c ∈ s, aeval y' c = 0 :=
    (w469651 S.E y').2 ((w473788.v294081.w486827 (E := S.E) w966634 hyy' w191256 w656973).1 w379464)
  refine (w473788.v294081.w486827 (E := S.E) w966634 w295042 w191256 w502804).2 ((w469651 Ω η').1 fun c hc => ?_)
  have w970608 : AlgebraicIndependent ℚ fun t : T' => W t := (S.w588566 _).1 hind
  obtain ⟨u, -, w108786⟩ := w370142.w317189 w295042
  have w205645 : u * b w277002 = 1 := by
    have := congrFun w108786 w277002
    rw [w502804, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have w992106 : b w277002 ≠ 0 := right_ne_zero_of_mul_eq_one w205645
  have w981112 : ∀ l, w854558 (G^[2] g) (fun t : T' => W t) (η' l) := by
    intro l
    have := w192698.w872400 hR w970608 b hbs (a := X l) (b := X w277002) ((w721313 l).mono hg1)
      ((w721313 w277002).mono hg1) (by simpa using w992106)
    rw [congrFun w108786 l, Pi.smul_apply, smul_eq_mul, eq_inv_of_mul_eq_one_left w205645, ← div_eq_inv_mul]
    simpa using this.mono (hG.w016201 1 (G g))
  have hsize := w722959 hG hR w970608 (d := G^[2] g) (hr.trans (hG.w016201 2 g))
    (V := V) hV c (w126071 c hc).1 (w126071 c hc).2 η' w981112
  have hle : G^[5] (G^[2] g) ≤ G' g := by
    rw [← Function.iterate_add_apply]
    exact (hG.w519721 (by have := hG.w877084 99 g; omega)).trans (by simpa using w513829.2 g)
  have w000881 : ∀ {F : Type} [Field F] [Algebra S.E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (bind₁ (fun l => X none * rename some (q l)) c) =
        aeval (fun l => u * aeval v (q l)) c := by
    intro F _ _ v u
    have hf : (fun i => aeval (fun o : Option ι => o.elim u v) (X none * rename some (q i))) =
        fun l => u * aeval v (q l) := by
      funext l
      rw [map_mul, aeval_X, aeval_rename]
      rfl
    rw [aeval_bind₁, hf]
  by_contra h0
  have key := w250915 (E := S.E) (hgen.1.w760784 (q w277002) w055743)
    (fun t : T' => some (t : ι)) hind (hgen.mono hle).2 (bind₁ (fun l => X none * rename some (q l)) c)
    (by rw [w000881, ← w018422]; exact hsize) (by rw [w000881, ← w018422]; exact h0)
  exact key (by rw [w000881, ← hy']; exact w336925 c hc)

end w387988.w430892
