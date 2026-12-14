import P.M57039
import P.M46436

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w175273
open MvPolynomial Filter w810138.F
open w228282 (w486896 w582045 v857391 w397363 w854883 w978083 w930791 w434812 w540491 w467120 w661483)
namespace w014075
variable {S S' : w014075} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → S.A} {q q' x : S.A}
abbrev v714144 (S : w014075) (K : Subfield ℂ) (p : S.A) : Set S.A := v807956 S.X S.θ K p
theorem v974390 (S : w014075) : w174506 S.θ w340002 S.X := (S.spec.sub _ S.spec.top).2
theorem w977758.v509008 (h : S.w977758 K 𝒰 p q) {V : Set S.A} (hV : v556251 S.X (w704162 S.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem w977758.v714144 (h : S.w977758 K 𝒰 p q) (h' : S.w977758 K 𝒰 p q') : q' ∈ S.v714144 K q := ⟨h'.1, fun f hf e => (h'.2 f hf).2 ((h.2 f hf).1 e)⟩
theorem w012378 {σ : Type} {x : ℕ → σ → ℂ} {ξ : σ → ℂ} (h : w978083 K 𝒰 x ξ) (P : MvPolynomial σ K) :
    aeval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) P = 0 := by
  have := h _ (w228282.v109832.2 ⟨P, rfl⟩)
  simp only [eval_map] at this
  exact this
theorem w524362 {σ τ : Type} {x : ℕ → σ → ℂ} {y : ℕ → τ → ℂ} {ξ : σ → ℂ} {η : τ → ℂ}
    (h : w978083 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ η)) (hη : AlgebraicIndependent K η)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), AlgebraicIndependent K (x m) ∧ ∀ i, y m i ∈ K) : AlgebraicIndependent K (Sum.elim ξ η) := by
  have inv : ∀ P, iterToSum K σ τ (sumToIter K σ τ P) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [sumToIter_C, iterToSum_C_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp only [map_mul, a, sumToIter_Xl, sumToIter_Xr, iterToSum_X, iterToSum_C_X]
  refine algebraicIndependent_iff.2 fun P hP => Function.LeftInverse.injective inv ?_
  rw [map_zero]
  ext α : 1
  refine algebraicIndependent_iff.1 hη _ ((w012378 (h.comp Sum.inr) _).2 ?_)
  filter_upwards [(w012378 h P).1 hP, e] with m u v
  have id : ∀ P : MvPolynomial (σ ⊕ τ) K, aeval (x m) (map (eval fun i => (⟨y m i, v.2 i⟩ : K)) (sumToIter K σ τ P)) =
      aeval (Sum.elim (x m) (y m)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [sumToIter_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp [a, sumToIter_Xl, sumToIter_Xr] <;> exact Or.inl rfl
  have z := congrArg (fun P => P.coeff α) (algebraicIndependent_iff.1 v.1 _ ((id P).trans u))
  simp only [coeff_map] at z
  have z' : aeval (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α) = 0 := z.trans (by simp)
  have := aeval_algebraMap_apply ℂ (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α)
  rw [z', map_zero] at this
  exact this
variable (G : w486896) (k : w582045)
include G
theorem w318652 (S : w014075) : w937705 S.X (w357546 S.θ) := (G.f.w602140 _ _ _ S.θ S.𝒯 S.model).1
theorem mono {W W' : Set S.A} (h : W ⊆ W') : S.w293545 W ≤ S.w293545 W' := (G.f.w398042 _ _ _ (w318652 G S)).2.2.2.1 W W' h
theorem w187158 (h : x ∈ S.X) : v556251 S.X (w704162 S.θ w340002) (S.sp x) :=
  have h := S.spec.sub _ (S.spec.least x h).1.1
  ((G.f.w177008 _ _ S.X S.θ).1 _ h.1.1).2.1 _ h.2
theorem w653150 [i : IsAlgClosed K] (h : x ∈ S.X) : w989219 S.X (w357546 S.θ) (S.v714144 K x) :=
  ((G.f.w508321 _ _ _ S.θ S.𝒯 S.model).2 S.v974390 K i x h).1
theorem w077909 (h : q ∈ S.X) (h' : x ∈ S.X) (e : x ∈ S.sp q) : S.sd x ≤ S.sd q :=
  mono G ((S.spec.least x h').2 ⟨(S.spec.least q h).1.1, e⟩)
theorem w977758.ev (h : S.w977758 K 𝒰 p q) (hp : ∀ m, p m ∈ S.X) : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ S.v714144 K q := by
  obtain ⟨s, s1, s2, w624511⟩ := w228282.w466859 (w318652 G S) (T := {f ∈ w704162 S.θ K | f q = 0})
    fun f hf => w228282.w951817 _ (Set.subset_univ _) hf.1
  exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
    ⟨hp m, fun f hf h0 => w624511 _ (hp m) y f ⟨hf, h0⟩⟩
include k
theorem w368709 [i : IsAlgClosed K] (h : x ∈ S.X) : S.w293545 (S.v714144 K x) = v857391 K (S.θ x) := by
  have n := S.model.ne x h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  exact eq_of_forall_le_iff fun r => ((((G.f.w508321 _ _ _ S.θ S.𝒯 S.model).2 S.v974390 K i x h).2 c hc).2 r).trans
    ((k.hRK _ _ K _ _ n n).1 c hc r).symm
theorem w272716 (h : q ∈ S.X) (e : x ∈ S.v714144 w340002 q) : S.sd x ≤ S.sd q ∧ S.w627172 x ≤ S.w627172 q :=
  ⟨w077909 G h e.1 (w540491 (w187158 G h) (S.spec.least q h).1.2 e), w228282.w492480 k.hRK (S.model.ne x e.1) e⟩
omit G in
theorem w831555 (R : S.v667774 S') (𝒰 : Ultrafilter ℕ) {p' : ℕ → S'.A} (hp : ∀ m, p m ∈ S.X) (hp' : ∀ m, p' m ∈ S'.X)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), R.R (p m) (p' m)) : ∃ q q', S.w977758 w340002 𝒰 p q ∧ S'.w977758 w340002 𝒰 p' q' ∧ R.R q q' ∧
      ∀ n, (∀ᶠ m in (𝒰 : Filter ℕ), n ≤ S.w627172 (p m) ∧ S'.w627172 (p' m) = 0) → S'.w627172 q' + n ≤ S.w627172 q ∧ S'.sd q' + n ≤ S.sd q := by
  obtain ⟨c₀, T, hT, ev⟩ := w228282.w114644 S.model 𝒰 hp
  obtain ⟨w870404, T', hT', w521630⟩ := w228282.w114644 S'.model 𝒰 hp'
  obtain ⟨ξ, hξ⟩ := (k.w377134 _ w340002 𝒰 (fun m => Sum.elim (v343061 S.θ c₀ (p m)) (v343061 S'.θ w870404 (p' m))) inferInstance).1
  obtain ⟨q, a1, a2, a3⟩ := w228282.w385455 S.model S.v974390 le_rfl hp hT ev (hξ.comp Sum.inl)
  obtain ⟨q', w747348, w583709, w462446⟩ := w228282.w385455 S'.model S'.v974390 le_rfl hp' hT' w521630 (hξ.comp Sum.inr)
  obtain rfl : ξ = Sum.elim (v343061 S.θ c₀ q) (v343061 S'.θ w870404 q') := by rw [a3, w462446]; ext (_ | _) <;> rfl
  obtain ⟨𝓡, r1, r2⟩ := R.cl
  have r : R.R q q' := (r2 q a1 q' w747348 _ _ (inv_ne_zero a2) (inv_ne_zero w583709)).1 fun f hf => by
    rw [← w228282.w949402, ← w228282.w949402]
    refine (hξ f (r1 f hf)).2 ?_
    filter_upwards [e, ev, w521630] with m u v v'
    rw [w228282.w949402, w228282.w949402]
    exact (r2 _ (hp m) _ (hp' m) _ _ (inv_ne_zero v.1) (inv_ne_zero v'.1)).2 u f hf
  refine ⟨q, q', ⟨a1, ?_⟩, ⟨w747348, ?_⟩, r, fun n hn => ?_⟩
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using w228282.w064024 (hξ.comp Sum.inl) a2 h1 h2 id (t := fun _ => 1) fun _ => w340002.one_mem
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using w228282.w064024 (hξ.comp Sum.inr) w583709 h1 h2 id (t := fun _ => 1) fun _ => w340002.one_mem
  have n1 := S.model.ne q a1
  have w570428 := S'.model.ne q' w747348
  obtain ⟨-, -, al, -, w807418⟩ := R.mem q q' r
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰)
    (P := fun (j : Fin n → S.κ) m => AlgebraicIndependent w340002 fun i => v343061 S.θ c₀ (p m) (j i)) Set.finite_univ).1 (by
      filter_upwards [hn, ev] with m u v
      have z := S.model.ne _ (hp m)
      exact (((k.hRK _ _ w340002 _ _ z z).1 c₀ v.1 n).1 u.1).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨j', hj'⟩ := ((k.hRK _ _ w340002 _ _ w570428 w570428).1 w870404 w583709 _).1 le_rfl
  have w399631 := w524362 (x := fun m i => v343061 S.θ c₀ (p m) (j i)) (y := fun m i => v343061 S'.θ w870404 (p' m) (j' i))
    (ξ := fun i => v343061 S.θ c₀ q (j i)) (by
      have e : ∀ (u : S.κ → ℂ) (v : S'.κ → ℂ), (fun i => Sum.elim u v (Sum.map j j' i)) =
        Sum.elim (fun i => u (j i)) fun i => v (j' i) := fun u v => by ext (_ | _) <;> rfl
      have := hξ.comp (Sum.map j j')
      rw [e, funext fun m => e (v343061 S.θ c₀ (p m)) (v343061 S'.θ w870404 (p' m))] at this
      exact this) hj'
    (by filter_upwards [hn, hj] with m u v
        exact ⟨v, fun i => (w228282.w918285 k.hRK (S'.model.ne _ (hp' m))).1 u.2 _ _⟩)
  generalize hz : Sum.elim (fun i => v343061 S.θ c₀ q (j i)) (fun i => S'.θ q' (j' i) / S'.θ q' w870404) = z at w399631
  have z0 : (fun o : Option _ => o.elim 1 z) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have w276667 : ∀ o : Option _, IsAlgebraic (w397363 w340002 (S.θ q)) (o.elim 1 z) := by
    rintro (_ | i | i) <;> rw [← hz]
    · exact isAlgebraic_one
    · exact isAlgebraic_algebraMap (⟨_, le_sup_right (a := w340002) (Subfield.subset_closure ⟨c₀, j i, rfl⟩)⟩ : w397363 w340002 (S.θ q))
    · exact al _ _
  have l1 := w228282.w604793 k.hRK n1 z0 fun c c' => by rw [div_eq_mul_inv]; exact (w276667 c').mul (w276667 c).inv
  have w079641 := ((k.hRK _ _ w340002 _ _ z0 z0).1 none one_ne_zero _).2 ⟨some ∘ finSumFinEquiv.symm, by
    simpa [Function.comp_def] using w399631.comp _ finSumFinEquiv.symm.injective⟩
  obtain ⟨-, u1, w780697, -⟩ := k.hRK _ _ w340002 _ _ n1 w570428
  have w991243 := w780697.1 al
  unfold w627172; omega
end w014075
open w014075

theorem v537254 (G : w486896) (k : w582045) : w811879 := by
  intro ι S h
  suffices main : ∀ s a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s → (∀ m, p m ∈ (S a).X) → (S a).w977758 w340002 𝒰 p q →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).w627172 (p m) ≤ (S a).sd (p m) + (S a).w627172 q from
    fun a 𝒰 p q => main _ a 𝒰 p q (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ s ih =>
  have w260135 := fun a => (G.f.w508321 _ _ _ (S a).θ (S a).𝒯 (S a).model).1
  have w645496 := fun a => (G.f.w913482 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.2
  have gen : ∀ a W, w989219 (S a).X (w357546 (S a).θ) W → W ⊆ (S a).X → ∃ w ∈ W, W ⊆ (S a).v714144 w340002 w ∧ (S a).w293545 W ≤ (S a).w627172 w :=
    fun a W w247127 w187560 => (w260135 a W w340002 w247127 w228282.w178316).imp fun w u => ⟨u.1, u.2, (mono G u.2).trans (w368709 G k (w187560 u.1)).le⟩
  have pos : ∀ a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).w977758 w340002 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), 0 < (S a).w627172 (p m)) →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).w627172 (p m) ≤ (S a).sd (p m) + (S a).w627172 q := by
    intro a 𝒰 p q hs hp lim ev
    obtain ⟨n, b, R, hR⟩ := (h a).1 _ (w434812 _ _ _ q) (w653150 G lim.1)
    obtain ⟨⟨i, e⟩, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (i : Fin n × ℕ) m =>
      ∃ x : (S a).A × (S (b i.1)).A, (x.1 ∈ (S a).v714144 w340002 q ∧ (R i.1).R x.1 x.2 ∧ 0 < i.2 ∧ i.2 ≤ (S a).w627172 x.1 ∧ (S (b i.1)).w627172 x.2 = 0) ∧
        (R i.1).R (p m) x.2 ∧ (S (b i.1)).sd x.2 + (R i.1).lam + (S a).w627172 (p m) ≤ (S a).sd (p m) + i.2)
      (Set.finite_univ.prod (Set.finite_Iic ((S a).w293545 ((S a).v714144 w340002 q))))).1 (by
        filter_upwards [ev, lim.ev G hp] with m u v
        obtain ⟨i, p', W, w247127, w187560, w850106, w392929, w705478, w231367, w372568⟩ := hR _ v u
        obtain ⟨w, x1, -, w838305⟩ := gen a W w247127 fun _ y => (w850106 y).1
        exact ⟨(i, _), ⟨trivial, mono G w850106⟩, (w, p'), ⟨w850106 x1, w392929 w x1, w231367, w838305, w705478⟩, w392929 _ w187560, w372568⟩)
    obtain ⟨x, x1, w838305⟩ := w661483 hi
    have hp' := fun m => ((R i).mem _ _ (x1 m).2.1).2.1
    obtain ⟨q₁, q', l1, w079641, r1, -⟩ := w831555 k (R i) 𝒰 hp hp' (w838305.mono fun _ y => y.1)
    obtain ⟨ω, q'', w166225, w285968, -, r2⟩ := w831555 k (R i) 𝒰 (fun m => (x1 m).1.1) hp' (Eventually.of_forall fun m => (x1 m).2.1)
    have w223984 := r2 e (Eventually.of_forall fun m => (x1 m).2.2.2)
    have y2 := w272716 G k lim.1 (w166225.v509008 (w434812 _ _ _ q) (Eventually.of_forall fun m => (x1 m).1))
    have w501625 := w272716 G k l1.1 (l1.v714144 lim)
    have w822701 := w272716 G k w285968.1 (w285968.v714144 w079641)
    have w372155 := ((R i).mem _ _ r1).2.2.2.1
    have w556408 : 0 < e := (x1 0).2.2.1
    filter_upwards [ih _ 𝒰 _ q'' (by omega) hp' w285968, w838305] with m u v
    have : (S (b i)).sd (x m).2 + (R i).lam + (S a).w627172 (p m) ≤ (S a).sd (p m) + e := v.2
    omega
  intro a 𝒰 p q hs hp lim
  rcases 𝒰.em fun m => 0 < (S a).w627172 (p m) with h0 | h0
  · exact pos a 𝒰 p q hs hp lim h0
  obtain ⟨J, b, R, w161820, n, N, ⟨j₀, h₀⟩, w513829⟩ := (h a).2
  suffices zero : ∀ t j, N < n j + t → ∀ (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).w977758 w340002 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), (S a).w627172 (p m) = 0 ∧ ∃ p', w161820 j (p m) p') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).w627172 q by
    filter_upwards [h0, zero (N + 1) j₀ (by omega) p q hs hp lim (h0.mono fun m u => ⟨by omega, h₀ _ (hp m)⟩)] with m u v
    omega
  intro t
  induction t with
  | zero => exact fun j u => absurd (w513829 j).1 (by omega)
  | succ t w340218 =>
  intro j hj p q hs hp lim ev
  obtain ⟨-, g1, ⟨ζ, w617143, g2⟩, w731638⟩ := w513829 j
  obtain ⟨p', hp', e1⟩ := w661483 (P := fun x => x ∈ (S (b j)).X) (Q := fun m x => w161820 j (p m) x ∧ (S (b j)).w627172 x = 0)
    (ev.mono fun m ⟨u, x, v⟩ => by
      obtain ⟨a1, a2, a3, -⟩ := (R j).mem _ _ (g1 _ _ v).1
      exact ⟨x, a2, v, Nat.le_zero.1 ((w228282.w604793 k.hRK ((S a).model.ne _ a1) ((S _).model.ne _ a2) a3).trans u.le)⟩)
  obtain ⟨q₁, q', l1, w079641, r1, r2⟩ := w831555 k (R j) 𝒰 hp hp' (e1.mono fun _ y => (g1 _ _ y.1).1)
  have w223984 := r2 0 (e1.mono fun _ y => ⟨Nat.zero_le _, y.2⟩)
  have y2 := w272716 G k l1.1 (l1.v714144 lim)
  have w501625 := w272716 G k lim.1 (lim.v714144 l1)
  have w372155 := ((R j).mem _ _ r1).2.2.2.1
  have fin : (∀ᶠ m in (𝒰 : Filter ℕ), (S (b j)).sd q' ≤ (S (b j)).sd (p' m) + (S (b j)).w627172 q') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).w627172 q := fun u => by
    filter_upwards [u, e1] with m u v
    have := (g1 _ _ v.1).2
    omega
  have hl := w079641.ev G hp'
  rcases 𝒰.em fun m => v383889 (S (b j)).X (S (b j)).θ (S (b j)).sp ((S (b j)).v714144 w340002 q') (p' m) with ju | ju
  · obtain ⟨w, w247127, w187560⟩ := w661483 (P := fun x => x ∈ (S (b j)).v714144 w340002 q' ∧ 0 < (S (b j)).w627172 x)
      (Q := fun m x => p' m ∈ (S (b j)).v714144 w340002 x ∧ (S (b j)).sd x ≤ (S (b j)).sd (p' m) + (S (b j)).w627172 x)
      (ju.mono fun m ⟨W, w247127, w187560, w850106, w392929, w705478⟩ => by
        obtain ⟨w, x1, w838305, w862646⟩ := gen _ W w247127 fun _ y => (w850106 y).1
        exact ⟨w, ⟨w850106 x1, lt_of_lt_of_le w392929 w862646⟩, w838305 w187560, (w705478 w x1).trans (Nat.add_le_add_left w862646 _)⟩)
    refine fin ?_
    filter_upwards [w187560, pos _ 𝒰 w q' (by omega) (fun m => (w247127 m).1.1) ⟨w079641.1, fun f hf =>
      ⟨fun x => Eventually.of_forall fun m => (w247127 m).1.2 f hf x, fun x => (w079641.2 f hf).2 ((x.and w187560).mono fun _ y => y.2.1.2 f hf y.1)⟩⟩
      (Eventually.of_forall fun m => (w247127 m).2)] with m u v
    omega
  obtain ⟨t₁, t1, t2, w823203⟩ := w228282.w823449 (w318652 G (S a)) (w434812 _ _ w340002 q) w340002.zero_mem
  obtain ⟨t₂, w748634, w874698, w673434⟩ := w228282.w823449 (w318652 G (S (b j))) (w434812 _ _ w340002 q') w340002.zero_mem
  obtain ⟨E, w926895, E2, w209888⟩ := w228282.w279180 ((((t1.union w748634).insert ζ).insert (S a).ζ).insert (S (b j)).ζ)
    (Set.insert_subset (w228282.w556295.2 (S _).alg) (Set.insert_subset (w228282.w556295.2 (S a).alg)
      (Set.insert_subset (w228282.w556295.2 w617143) (Set.union_subset t2 w874698))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff] at E2
  obtain ⟨w020316, w209388, w574720, w251368, w640571⟩ := E2
  have w246706 := w467120 w251368 w823203
  have w078122 := w467120 w640571 w673434
  obtain ⟨c, e, hA⟩ := (S (b j)).arith E _ w926895 w078122
  rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ x, v089376 (S (b j)).X (S (b j)).θ σ (p' m) x →
    ∀ d, w047238 E d ((S (b j)).θ x) → (S (b j)).w632472 ((S (b j)).sp x) (c * d ^ e) with hx | hx
  · have f := k.w303505 _ _ _ _ _ _ _ _ _ (S (b j)).model (S _).spec (S _).orbit E (w228282.w178316.mono w209888).to_subtype w020316 _ w078122 c e
    obtain ⟨Z, -, w512847⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun Z m => Z = (S (b j)).sp (p' m)) f).1 (by
      filter_upwards [hl, e1, ju, hx] with m x1 w838305 w862646 w023185
      exact ⟨_, ⟨p' m, x1, fun c₀ i => w228282.w318787 E ((w228282.w918285 k.hRK ((S _).model.ne _ (hp' m))).1 w838305.2 c₀ i), w862646, rfl, w023185⟩, rfl⟩)
    refine fin (w512847.mono fun m u => (w077909 G (hp' m) w079641.1 (w079641.v509008 (w187158 G (hp' m)) (w512847.mono fun m' v => ?_))).trans (Nat.le_add_right _ _))
    rw [← u, v]; exact ((S _).spec.least _ (hp' m')).1.2
  obtain ⟨F, hF⟩ := w731638 c
  obtain ⟨j', -, w206100⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun j' m => ∃ x,
    (x ∈ (S a).v714144 w340002 q ∧ n j < n j' ∧ (S a).w627172 x = 0 ∧ ∃ x', w161820 j' x x') ∧ (S a).v714144 E x = (S a).v714144 E (p m) ∧ (S a).sd x = (S a).sd (p m))
    F.finite_toSet).1 (by
      filter_upwards [hl, e1, ju, hx, ev, lim.ev G hp] with m x1 w838305 w862646 w023185 w330657 w291764
      simp only [not_forall] at w023185
      obtain ⟨σ, hσ, y, c1, d, hd, w597550⟩ := w023185
      obtain ⟨w531433, w644158⟩ := ((((w645496 _ σ (hσ _ w020316)).2 _ _ c1).2 E hσ).2 _ w078122)
      obtain ⟨σ', y', hσ', c2, id⟩ := (hA d y (w531433.1 x1) hd fun j => w862646 (w644158 j)).resolve_left w597550
      obtain ⟨x, w915672, -⟩ := (S a).spec.w670872 σ (hσ _ w209388) _ (hp m)
      obtain ⟨x', w905775, -⟩ := (S a).spec.w670872 σ' (hσ' _ w209388) _ w915672.2.1
      obtain ⟨j', m1, w066881, w894543⟩ := hF _ _ (g2 σ' (hσ' _ w574720) _ _ _ _ (g2 σ (hσ _ w574720) _ _ _ _ w838305.1 w915672 c1) w905775 c2) id
      obtain ⟨f1, f2⟩ := (w645496 _ σ (hσ _ w209388)).2 _ _ w915672
      obtain ⟨w207706, w816711⟩ := (w645496 _ σ' (hσ' _ w209388)).2 _ _ w905775
      exact ⟨j', m1, x', ⟨((w816711 E hσ').2 _ w246706).1.1 (((f2 E hσ).2 _ w246706).1.1 w291764), w066881,
        (w228282.w918285 k.hRK ((S a).model.ne _ w905775.2.1)).2 (w228282.w091721 w905775 (w228282.w091721 w915672
          ((w228282.w918285 k.hRK ((S a).model.ne _ (hp m))).1 w330657.1))), w894543⟩, (w816711 E hσ').1.trans (f2 E hσ).1, w207706.trans f1⟩)
  obtain ⟨x, x1, w838305⟩ := w661483 w206100
  choose x' hx' using fun m => (x1 m).2.2.2
  have w507285 := fun m => ((w513829 j').2.1 _ _ (hx' m)).1
  obtain ⟨q₂, -, w166225, -⟩ := w831555 k (R j') 𝒰 (fun m => (x1 m).1.1) (fun m => ((R j').mem _ _ (w507285 m)).2.1) (Eventually.of_forall w507285)
  have m1 := w166225.v509008 (w434812 _ _ _ q) (Eventually.of_forall fun m => (x1 m).1)
  have w066881 : q ∈ (S a).v714144 E q₂ := ⟨lim.1, fun f hf u => (lim.2 f (w228282.w951817 _ w209888 hf)).2 (by
    filter_upwards [(w166225.2 f (w228282.w951817 _ w209888 hf)).1 u, w838305] with m v w
    exact (w.1.ge (w930791 _ _ (hp m))).2 f hf v)⟩
  have w277091 : ∀ y ∈ (S a).X, (S a).w627172 y = v857391 E ((S a).θ y) := fun y u =>
    ((k.hRK _ _ E _ _ ((S a).model.ne y u) ((S a).model.ne y u)).2.2.2 w340002 w209888).2 fun _ => w228282.w318787 E
  have w894543 := w228282.w492480 k.hRK ((S a).model.ne q lim.1) w066881
  rw [← w277091 _ lim.1, ← w277091 _ w166225.1] at w894543
  have w258653 : (S a).v714144 w340002 q₂ = (S a).v714144 w340002 q := by_contra fun ne => by
    have := ((G.f.w398042 _ _ _ (w318652 G (S a))).2.2.2.2 _ (w653150 G w166225.1)).2 _ (w653150 G lim.1)
      ((w540491 (w434812 _ _ _ q) m1).ssubset_of_ne ne)
    exact absurd (((w368709 G k lim.1).le.trans w894543).trans (w368709 G k w166225.1).ge) (not_le.2 this)
  have w556408 := w272716 G k lim.1 m1
  have w620099 := w272716 G k w166225.1 (w258653.ge (w930791 _ _ lim.1))
  have w273586 := (x1 0).2.1
  filter_upwards [w340218 j' (by omega) x q₂ (by omega) (fun m => (x1 m).1.1) w166225
    (Eventually.of_forall fun m => (x1 m).2.2), w838305] with m u v
  omega

theorem w275343 (G : w486896) (k : w582045) : w160539 := by
  intro ι S a co em V hV
  by_contra hinf
  obtain ⟨s, w533624⟩ := ((G.f.w177008 _ _ (S a).X (S a).θ).1 V hV.1).1
  obtain ⟨n, κ, K, w456038, w475049, w303567, w824431, w353047, w629055⟩ := w228282.w881357 s
  have w246706 : v556251 (S a).X (w704162 (S a).θ K) V := w467120 (Subfield.closure_le.2 w629055) w533624
  have VX : V ⊆ (S a).X := by obtain ⟨T, -, rfl⟩ := w246706; exact fun _ h => h.1
  have w309973 := fun x u => ((G.f.w913482 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.1 K w475049 x u).2
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ (S a).v714144 K T → ((S a).sd T : ℤ) - v857391 K ((S a).θ T) ≤ w316019 _ _ (S a).w060384 (W m).1 →
      (W m).1 = (S a).v714144 K T := fun m T hT h1 h2 => by_contra fun ne => by
    have := (W m).2.2.2 _ (w653150 G (VX hT)) (h1.ssubset_of_ne ne) (w540491 w246706 hT)
    rw [w309973 T (VX hT) _ (w930791 _ _ (VX hT)) subset_rfl] at this
    rw [← w368709 G k (VX hT)] at h2
    exact absurd this (not_lt.2 h2)
  choose p p1 p2 using fun m => (G.f.w508321 _ _ _ (S a).θ (S a).𝒯 (S a).model).1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 w303567)
  have w119351 : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp := fun m => VX (w119351 m)
  have lo : ∀ m, ((S a).sd (p m) : ℤ) - v857391 K ((S a).θ (p m)) ≤ w316019 _ _ (S a).w060384 (W m).1 := fun m => by
    have e2 : (S a).w293545 (W m).1 ≤ _ := (mono G (p2 m)).trans (w368709 G k (hp m)).le
    rw [w309973 _ (hp m) _ (p1 m) (p2 m)]
    exact sub_le_sub_left (by exact_mod_cast e2) _
  obtain ⟨b, e, e1, e2⟩ := em n κ K w456038 w475049 w824431 w353047
  obtain ⟨q, lim, w079641⟩ := e2 (hyperfilter ℕ) p hp
  obtain ⟨i, hi⟩ := (e1 q lim.1).2
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = (S a).v714144 K q := by
    filter_upwards [co b _ _ _ (fun m => ((e1 _ (hp m)).1 i).1) (w079641 i), lim.ev G hp] with m x y
    refine opt m q (lim.v509008 w246706 (Eventually.of_forall w119351)) ((p2 m).trans (w540491 (w434812 _ _ _ _) y)) (le_trans ?_ (lo m))
    obtain ⟨-, w223984, -⟩ := (e1 q lim.1).1 i
    obtain ⟨-, y2, w501625⟩ := (e1 _ (hp m)).1 i
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end w175273
