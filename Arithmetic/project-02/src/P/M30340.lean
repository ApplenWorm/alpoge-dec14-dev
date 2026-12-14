module
public import P.M08659
public import P.M04011
public import P.M49372
public import P.M17270
public import P.M12406
public import P.M82951
public import P.M50838
public import P.M85583
public import P.M68119
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892.w525055
open MvPolynomial w439130.V.w618655

theorem w933557 {S : w192698} {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R]
    [IsScalarTower S.k S.E R] (w729349 : Fin (S.r + 1) → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (u : Fin (S.r + 1) → R) :
    aeval u (aeval (Sum.elim X fun i => C (w729349 i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E R (w729349 i)) P := by
  rw [← AlgHom.restrictScalars_apply S.k, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

theorem w318566 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) {S : w192698} {g M : ℕ} {θ : S.k}
    (hS : S.w534570 g θ) (w998494 : g ≤ M) {q : S.G.v294081 S.E} {w959722 : Fin (S.r + 1) → S.E} (hq : q.v753664 w959722)
    (hxq : ∀ l, w536890 M fun _ : Unit => w959722 l) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : e o = 1)
    (h0 : (0 : S.G.v294081 S.E).v753664 e) (l : Fin (S.r + 1)) : w536890 (G^[2] M) fun _ : Unit => e l := by
  classical
  obtain ⟨_, ⟨-, ⟨μ, hμ0, w611074, w661051⟩, -⟩, hL⟩ := hS
  obtain ⟨j, l', hj⟩ := S.G.complete S.E q q w959722 w959722 hq hq
  have hz : (q - q).v753664 fun l => aeval (Sum.elim w959722 w959722) (S.G.law j l) := S.G.sound S.E q q w959722 w959722 hq hq j l' hj
  rw [sub_self] at hz
  obtain ⟨u, hu, w219420⟩ := w473788.v294081.v753664.w317189 h0 hz
  choose qq hqb w221290 using hL
  set W : Option (Fin (S.r + 1)) → S.E := fun p => Option.elim p (algebraMap S.k S.E θ) w959722 with w591657
  have w107972 : ∀ l, aeval (Sum.elim w959722 w959722) (S.G.law j l) =
      aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) := by
    intro l
    rw [w120936 S (w221290 j l), aeval_rename]
    refine congrArg (fun f => aeval f (qq j l)) (funext fun p => ?_)
    rcases p with _ | (i | i) <;> rfl
  have hW : ∀ p, w536890 M fun _ : Unit => W p := by
    rintro (_ | i)
    · refine ⟨μ, hμ0, w611074.mono w998494, ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [w661051, map_zero] at h1
      exact h1
    · exact hxq i
  have hB : ∀ l, v992012 M (rename (Option.map (Sum.elim id id)) (qq j l)) := fun l =>
    ((w951798 _ (Option (Fin (S.r + 1))) g g (qq j l) (qq j l)).2.2.2.2.2.2.2.2.2.1 (hqb j l) _).mono w998494
  have hlo : aeval (Sum.elim w959722 w959722) (S.G.law j o) = u := by
    have := congrFun w219420 o
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_one] at this
    exact this
  have w298783 : e l = aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) /
      aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) := by
    rw [← w107972, ← w107972, hlo]
    have := congrFun w219420 l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hu]
  have hB0 : aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) ≠ 0 := by rw [← w107972, hlo]; exact hu
  rw [w298783]
  exact w674362 hG hT W hW (hB l) (hB o) hB0

theorem w751063 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (w282145 : w493200 G) (w226031 : w880061 G)
    (w731079 : w527689 G) (S : w192698) {g : ℕ} {θ : S.k} (hA : S.v214945 g θ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.v294081 L} {w358246 : Fin (S.r + 1)}
    {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))} (hδ : S.w470033 g δ w358246 b T)
    {H : AddSubgroup (S.G.v294081 S.E)} (hH : S.w213036 δ = H) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E}
    (he : S.ω.w402805 o e) (h0 : (0 : S.G.v294081 S.E).v753664 e) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω) (_ : IsScalarTower S.k S.E Ω)
      (Z Φ : S.G.v294081 Ω) (ζ : Fin (S.r + 1) → Ω) (n N : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
      (V : Finset S.E), Z.v753664 ζ ∧ ζ o = 1 ∧ S.w213036 Z = Set.univ ∧ 0 < n ∧ n ≤ G^[5] g ∧
      w943134 (G^[3 * n + 30] g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      (∀ l, eval e (f l) = e l) ∧ Φ.v753664 (fun l => aeval ζ (f l)) ∧
      S.w785189 (H : Set (S.G.v294081 S.E)) (Φ - n • Z) ∧
      ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Z = Z + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hS : S.w534570 g θ := hA.1
  have hr : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  obtain ⟨K₀, _, _, _, _, Z, w737203, ζ, T₀, w512847, w336062, hgen⟩ := w278811 S hA
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  set w956156 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z with w503238
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  have w654995 : w956156.v753664 ξ := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) w512847.2.1
  have w551719 : S.w213036 w956156 = Set.univ := by
    have h := S.w052213 (IsScalarTower.toAlgHom S.E K₀ Ω) Z
    rw [w336062] at h
    exact h
  obtain ⟨n, Ψ, o', y, w143865, w396298, w005232, hinv, hy, w124298, w336925⟩ := w686094 hG hT w226031 S hS w512847 w336062 hδ hH Ω
  set m₁ := G^[3 * n + 10] g with hm₁
  have w374007 : g ≤ m₁ := hG.w016201 _ g
  have hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ hσ
    refine hinv σ 0 H.zero_mem ?_
    rw [map_zero, add_zero]
    have h1 := S.G.w508735 S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) w654995
    have h2 : (fun l => ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) (ξ l)) = ξ := funext fun l => hσ l
    rw [h2] at h1
    exact w473788.v294081.v753664.ext h1 w654995
  obtain ⟨κ, _, c, d, A, -, hc, w914168, w318764, w706492⟩ := w801142 hG hT w731079 S w374007 hr w512847 Ω hy w124298 w336925 hfix
  set a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => aeval (Sum.elim X fun i => C (c i)) (A l)
    with ha
  have w753814 : Ψ.v753664 fun l => aeval ξ (a l) := by simpa only [ha, w402582] using w706492
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, aeval ξ (a l₀) ≠ 0 := by
    by_contra h
    exact w753814.v915263 (funext fun l => not_not.1 fun h' => h ⟨l, h'⟩)
  set m₂ := G^[6] m₁ with hm₂
  have w771784 : g ≤ m₂ := w374007.trans (hG.w016201 6 m₁)
  have hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) (A l₀) ≠ 0 := by
    intro w918091
    apply hl₀
    rw [ha, w402582]
    have h1 : (Sum.elim ξ fun i => algebraMap S.E Ω (c i)) =
        algebraMap K₀ Ω ∘ Sum.elim ζ fun i => algebraMap S.E K₀ (c i) := by
      funext s
      rcases s with i | i
      · rfl
      · simp [IsScalarTower.algebraMap_apply S.E K₀ Ω]
    rw [h1, aeval_algebraMap_apply, w918091, map_zero]
  obtain ⟨q, w959722, -, hq, w007442, w592817⟩ := w068408 hG hT w282145 S w771784 (hr.trans w771784) w512847 c hc (A l₀) (w914168 l₀) hF0
  have w894922 : eval w959722 (a l₀) ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    change aeval w959722 (aeval (Sum.elim X fun i => C (c i)) (A l₀) : MvPolynomial (Fin (S.r + 1)) S.E) ≠ 0
    rw [w402582]
    simpa using w592817
  have w019127 : w956156.w440010 S.E (0 : S.G.v294081 S.E) := by
    have : (0 : S.G.v294081 S.E) ∈ S.w213036 w956156 := by rw [w551719]; trivial
    exact this
  have he1 : e o = 1 := he.2.1
  have w938824 : ξ o ≠ 0 := w473788.v294081.w440010.v915263 w019127 w654995 h0 (by rw [he1]; exact one_ne_zero)
  set w907214 : Fin (S.r + 1) → Ω := (ξ o)⁻¹ • ξ with w301403
  have w831543 : w956156.v753664 w907214 := w654995.smul (inv_ne_zero w938824)
  have w601091 : w907214 o = 1 := by simp [w301403, w938824]
  have w410647 : Ψ.v753664 fun l => aeval w907214 (a l) := by
    have h1 : (fun l => aeval w907214 (a l)) = ((ξ o)⁻¹ ^ d) • fun l => aeval ξ (a l) := by
      funext l
      rw [w301403, w465852 (w318764 l)]
      rfl
    rw [h1]
    exact w753814.smul (pow_ne_zero _ (inv_ne_zero w938824))
  obtain ⟨j₀, i₀, w095346⟩ := S.G.complete S.E (0 : S.G.v294081 S.E) q e w959722 h0 hq
  set w729349 : Fin (S.r + 1) → S.E := fun i => aeval (Sum.elim e w959722) (S.G.law j₀ i) with w173639
  have w741596 : (0 - q).v753664 w729349 := S.G.sound S.E (0 : S.G.v294081 S.E) q e w959722 h0 hq j₀ i₀ w095346
  obtain ⟨j₁, i₁, hj₁⟩ := S.G.complete S.E (0 : S.G.v294081 S.E) (0 - q) e w729349 h0 w741596
  set w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun l => aeval (Sum.elim X fun i => C (w729349 i)) (S.G.law j₁ l) with hw
  have hwe : ∀ l, eval e (w l) = aeval (Sum.elim e w729349) (S.G.law j₁ l) := fun l => by
    have h := w933557 (R := S.E) w729349 (S.G.law j₁ l) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have w221290 : q.v753664 fun l => eval e (w l) := by
    have h1 : (0 - (0 - q)).v753664 fun l => aeval (Sum.elim e w729349) (S.G.law j₁ l) :=
      S.G.sound S.E (0 : S.G.v294081 S.E) (0 - q) e w729349 h0 w741596 j₁ i₁ hj₁
    rw [sub_sub_cancel] at h1
    simpa only [hwe] using h1
  obtain ⟨u₀, w407711, hwx⟩ := w473788.v294081.v753664.w317189 hq w221290
  obtain ⟨w538684, w117710⟩ := w292994 S w512847.1 w512847.2.1 hgen w336062 Ω q
  have w232765 : (S.G.map S.homogeneous ((w538684 : Ω →ₐ[S.E] Ω).restrictScalars S.k) w956156).v753664
      fun l => aeval w907214 (w l) := by
    rw [w117710]
    have w713276 : aeval w907214 (w i₁) ≠ 0 := fun h' =>
      hj₁ (by rw [← hwe i₁]; exact w047818.w712243 S w831543 h0 w601091 he1 w019127 h')
    have hc' : (S.const Ω (0 - q)).v753664 fun i => algebraMap S.E Ω (w729349 i) :=
      S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) w741596
    have h1 : (w956156 - S.const Ω (0 - q)).v753664
        fun l => aeval (Sum.elim w907214 fun i => algebraMap S.E Ω (w729349 i)) (S.G.law j₁ l) :=
      S.G.sound Ω w956156 _ w907214 _ w831543 hc' j₁ i₁ (by rw [← w933557]; exact w713276)
    have h2 : w956156 - S.const Ω (0 - q) = w956156 + S.const Ω q := by rw [map_sub, map_zero]; abel
    rw [h2] at h1
    simpa only [hw, w933557] using h1
  have w857824 := w047818.w754382 S w831543 (w538684 : Ω →ₐ[S.E] Ω) w232765 w318764 w410647
  obtain ⟨J₀, w896890, -, w136355⟩ := w047818.w792298 S w831543 w601091 h0 he1 w019127
  have w879684 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [w299455 hwx (w318764 l₀)]
    exact mul_ne_zero (pow_ne_zero _ w407711) w894922
  obtain ⟨w379273, w787331, w202289⟩ := w896890 _ _ w857824 l₀ (hΛ l₀) w879684
  set v : Fin (S.r + 1) → S.E := fun m => eval e (bind₁ w (a m)) with w573381
  obtain ⟨j₂, i₂, hj₂⟩ := S.G.complete S.E w379273 w379273 v v w787331 w787331
  have w808970 : (w379273 - w379273).v753664 fun l => aeval (Sum.elim v v) (S.G.law j₂ l) :=
    S.G.sound S.E w379273 w379273 v v w787331 w787331 j₂ i₂ hj₂
  rw [sub_self] at w808970
  obtain ⟨μ₀, hμ₀, w421773⟩ := w473788.v294081.v753664.w317189 h0 w808970
  have hv' : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e w729349) (S.G.law j₁ l')) c) (A m) := by
    intro m
    have h1 : v m = aeval (fun i => eval e (w i)) (a m) := by
      rw [w573381]
      exact (aeval_bind₁ e w (a m))
    rw [h1, ha]
    simp only
    rw [w402582]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact hwe i
    · simp
  set W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E :=
    fun p => Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim w959722 e)) with hW
  obtain ⟨U, w623420, w344452, w198619⟩ := w176672 S hS w771784 (by omega) c A w914168 j₀ j₁ j₂ w959722 e w729349 v
    (fun _ => rfl) hv' W (fun _ => rfl)
  have hinner : ∀ (R : Type) [Field R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (x : Fin (S.r + 1) → R), (fun m => aeval (Sum.elim (fun l' => aeval (Sum.elim x fun i => algebraMap S.E R (w729349 i))
        (S.G.law j₁ l')) fun i => algebraMap S.E R (c i)) (A m)) = fun m => aeval x (bind₁ w (a m)) := by
    intro R _ _ _ _ x
    funext m
    rw [aeval_bind₁, ha]
    simp only
    rw [w402582]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact (w933557 w729349 _ x).symm
    · rfl
  have w494636 : ∀ l, aeval (Sum.elim e W) (U l) = μ₀ * e l := by
    intro l
    have h1 := w198619 S.E e l
    rw [hinner S.E e] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 := congrFun w421773 l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact h1
  obtain ⟨w236054, w819613, w320979⟩ := w344452 o
  have w296000 : aeval W w236054 = μ₀ := by rw [w320979, w494636 o, he1, mul_one]
  set M := G^[8] m₂ with hM
  have w518990 : m₂ ≤ M := hG.w016201 8 m₂
  have w298567 : ∀ l, w536890 M fun _ : Unit => e l := by
    intro l
    have h := w318566 hG hT hS (w771784.trans (hG.w016201 6 m₂)) hq w007442 he1 h0 l
    rw [← Function.iterate_add_apply] at h
    exact h
  have hWs : ∀ p, w536890 M fun _ : Unit => W p := by
    rintro (_ | (i | (i | i)))
    · obtain ⟨_, ⟨-, ⟨μ, hμ0, w611074, w661051⟩, -⟩, -⟩ := hS
      refine ⟨μ, hμ0, w611074.mono (w771784.trans w518990), ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [w661051, map_zero] at h1
      exact h1
    · exact (hc i).mono w518990
    · exact (w007442 i).mono (hG.w324033 (by norm_num) le_rfl)
    · exact w298567 i
  have w728376 : 5 * m₂ ^ 4 ≤ M := by
    have h1 : m₂ ≤ G^[1] m₂ + 2 := by have := hG.w016201 1 m₂; omega
    have h2 : 4 ≤ G^[1] m₂ + 2 := by have := hG.w188650 m₂; simp only [Function.iterate_one]; omega
    have h3 : m₂ ^ 4 ≤ G^[2] m₂ := hG.w738684 h1 h2
    have h4 : 5 ≤ G^[2] m₂ := le_trans (by norm_num) (hG.w397981 m₂)
    exact (hG.v904578 h4 h3).trans (hG.w324033 (by norm_num) le_rfl)
  have hrM : S.r + 1 ≤ M := hr.trans (w771784.trans w518990)
  obtain ⟨N, f, V₀, w846249, w118556, hfh, w436129⟩ := w756664 hG hT W hWs U (fun l => (w623420 l).mono w728376) hrM
    (w819613.mono w728376) (by rw [w296000]; exact hμ₀) o
  have hfe : ∀ l, eval e (f l) = e l := by
    intro l
    have h := w436129 S.E e he1 l
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : eval e (f l) = (aeval W w236054)⁻¹ * aeval (Sum.elim e W) (U l) := h
    rw [h', w296000, w494636 l, inv_mul_cancel_left₀ hμ₀]
  set Φ := S.G.map S.homogeneous ((w538684 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - S.const Ω w379273 with hΦ
  have w194703 : (S.const Ω w379273).v753664 fun m => algebraMap S.E Ω (v m) :=
    S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) w787331
  have w516097 : ∀ l, aeval (Sum.elim w907214 fun p => algebraMap S.E Ω (W p)) (U l) =
      aeval (Sum.elim (fun m => aeval w907214 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
    intro l
    have h := w198619 Ω w907214 l
    rw [hinner Ω w907214] at h
    exact h
  have hUo : aeval (Sum.elim w907214 fun p => algebraMap S.E Ω (W p)) (U o) ≠ 0 := by
    intro h'
    have h'' : aeval w907214 (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) = 0 := by
      rw [w402582]
      exact h'
    have h2 := w047818.w712243 S w831543 h0 w601091 he1 w019127 h''
    have h3 : eval e (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) =
        aeval (Sum.elim e W) (U o) := by
      have := w402582 (K := S.E) W (U o) e
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [h3, w494636 o, he1, mul_one] at h2
    exact hμ₀ h2
  have w133111 : Φ.v753664 fun l =>
      aeval (Sum.elim (fun m => aeval w907214 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) :=
    S.G.sound Ω _ _ _ _ w857824 w194703 j₂ o (by rw [← w516097]; exact hUo)
  have w279373 : Φ.v753664 fun l => aeval w907214 (f l) := by
    have h1 : (fun l => aeval w907214 (f l)) = (algebraMap S.E Ω μ₀)⁻¹ • fun l =>
        aeval (Sum.elim (fun m => aeval w907214 (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
      funext l
      rw [w436129 Ω w907214 w601091 l, w296000, map_inv₀, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact w516097 l
    rw [h1]
    exact w133111.smul (inv_ne_zero ((map_ne_zero _).2 hμ₀))
  have w237597 := w541727 S (H : Set (S.G.v294081 S.E)) (w538684 : Ω →ₐ[S.E] Ω) w005232
  have w740437 : S.G.map S.homogeneous ((w538684 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • w956156 - Ψ) =
      n • w956156 + n • S.const Ω q - S.G.map S.homogeneous ((w538684 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ := by
    rw [map_sub, map_nsmul, w117710, smul_add]
  set X₁ := S.G.map S.homogeneous ((w538684 : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - n • w956156 - n • S.const Ω q with hX₁
  have w463416 : S.w785189 (H : Set (S.G.v294081 S.E)) X₁ := by
    have h1 := w932462.w683122.w946499 S H
      (w143142 S (H : Set (S.G.v294081 S.E)) (K := Ω) H.zero_mem) w237597
    have h2 : S.const Ω 0 - S.G.map S.homogeneous ((w538684 : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • w956156 - Ψ) = X₁ := by
      rw [w740437, map_zero, hX₁]
      abel
    rwa [h2] at h1
  have w781847 := w602452 w896890 w831543 h0 (hΛ o) he1
  have w768266 := w951602 w896890 q
  have hJX : (X₁, w379273 - n • q) ∈ J₀ := by
    have := J₀.sub_mem (J₀.sub_mem w202289 (J₀.nsmul_mem w781847 n)) (J₀.nsmul_mem w768266 n)
    simpa [Prod.smul_mk, Prod.mk_sub_mk, hX₁] using this
  have hmem : w379273 - n • q ∈ H := w956090 hH w463416 (w136355 _ _ hJX)
  have w688441 : S.w785189 (H : Set (S.G.v294081 S.E)) (Φ - n • w956156) := by
    have h1 := w932462.w683122.w946499 S H w463416
      (w143142 S (H : Set (S.G.v294081 S.E)) (K := Ω) hmem)
    have h2 : X₁ - S.const Ω (w379273 - n • q) = Φ - n • w956156 := by
      rw [hX₁, hΦ, map_sub, map_nsmul]
      abel
    rwa [h2] at h1
  have hinv' : ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω,
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) w956156 = w956156 + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
    intro s hs
    obtain ⟨σs, w619246⟩ := w292994 S w512847.1 w512847.2.1 hgen w336062 Ω s
    refine ⟨σs, w619246, ?_⟩
    have w822709 : S.G.map S.homogeneous ((w538684.symm : Ω →ₐ[S.E] Ω).restrictScalars S.k) w956156 = w956156 - S.const Ω q := by
      have h := w047818.v738331 S w538684 w956156
      rw [w117710, map_add, w047818.v562507] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((w538684.trans (σs.trans w538684.symm) : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k) w956156 = w956156 + S.const Ω s := by
      rw [w047818.w767807, w117710, w047818.w767807, map_add, w619246, w047818.v562507, map_add,
        map_add, w822709, w047818.v562507, w047818.v562507]
      abel
    have h := hinv _ s hs hconj
    simp only [w047818.w767807] at h
    have h' := congrArg (S.G.map S.homogeneous ((w538684 : Ω →ₐ[S.E] Ω).restrictScalars S.k)) h
    rw [w047818.w940604] at h'
    rw [hΦ, map_sub, h', w047818.v562507]
  have w790689 : w943134 M (Finset.univ.image e) := by
    refine ⟨(Finset.card_image_le.trans (by simp)).trans hrM, fun t ht => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact w298567 l
  have w406998 := w846249.v005054 w790689
  have hbound : G^[3] M + M ≤ G^[3 * n + 30] g := by
    have h1 : G^[3] M + M ≤ G^[4] M := hG.v707039 le_rfl (hG.w016201 3 M)
    have h2 : G^[4] M = G^[4 + (8 + (6 + (3 * n + 10)))] g := by
      simp only [hM, hm₂, hm₁, Function.iterate_add_apply]
    rw [h2] at h1
    exact h1.trans (hG.w324033 (by omega) le_rfl)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, w956156, Φ, w907214, n, N, f,
    V₀ ∪ Finset.univ.image e, w831543, w601091, w551719, w143865, w396298, w406998.mono hbound, fun l =>
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)),
        fun α => Finset.mem_union_left _ (w118556 l α)⟩, hfh, hfe, w279373, w688441, hinv'⟩

end w387988.w430892.w525055
