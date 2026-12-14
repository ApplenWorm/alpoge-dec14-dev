module

public import P.M81284

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w159237
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

theorem w176721 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem w903274 (n : ℕ) : w117678 p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [w117678, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem w486378 (a b : w617383 p j) : w135277 (a + b) = w135277 a + w135277 b :=
  Finsupp.ext fun i => w142077 (a i) (b i)
theorem w740991 (s : ZMod p) (a : w617383 p j) : w135277 ((s.val : ZMod (p ^ (j + 1))) • a) = s • w135277 a :=
  Finsupp.ext fun i => (w197875 _ (a i)).trans (by rw [w903274, ZMod.natCast_zmod_val]; rfl)
theorem w688438 (i : ℕ) : w135277 (v663444 i : w617383 p j) = Finsupp.single i 1 := by
  rw [w135277, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), w903274, Nat.cast_one]
theorem w618105 (g : w234091 p j) : LinearIndependent (ZMod p) ![w135277 (v099498 g 0), w135277 (v099498 g 1)] := by
  obtain ⟨b, -, hb, -⟩ := w045009 (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : v954643 p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, w688438]

def v427928 : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem w812321 (s : OnePoint (ZMod p)) : s ≠ v427928 s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem w309234 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![w990774 p d d' s, w990774 p d d' (v427928 s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [w990774, v427928] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem w018845 {d d' : v954643 p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    w990774 p d d' s ≠ 0 := (w309234 h s).ne_zero 0

structure w390194 (g g' : w234091 p j) (s : OnePoint (ZMod p)) : Prop where
  line : w864189 (v099498 g' 0) = w339665 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) s
  w212481 : w864189 (v099498 g' 1) = w734374 (w864189 (v099498 g 0)) (w864189 (v099498 g 1)) s
  w863929 : w135277 (v099498 g' 0) = w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) s
  w838710 : w135277 (v099498 g' 1) = w990774 p (w135277 (v099498 g 0)) (w135277 (v099498 g 1)) (v427928 s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (v099498 g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (v099498 g '' ({0, 1} : Finset ℕ))
private theorem w414685 {a b : w617383 p j} (h : LinearIndependent (ZMod p) ![w135277 a, w135277 b]) :
    ∃ g : w234091 p j, v099498 g 0 = a ∧ v099498 g 1 = b := by
  obtain ⟨g, hg⟩ := w911203 ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem w220750 (g : w234091 p j) (s : OnePoint (ZMod p)) : ∃ g', w390194 g g' s := by
  have h := w618105 g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := w414685 (a := v099498 g 1) (b := v099498 g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg w864189 e₀, congrArg w864189 e₁, congrArg w135277 e₀, by simp [e₁, w990774, v427928], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have w199037 : w135277 (v099498 g 0 + (s.val : ZMod (p ^ (j + 1))) • v099498 g 1) = w135277 (v099498 g 0) + s • w135277 (v099498 g 1) := by
      rw [w486378, w740991]
    obtain ⟨g', e₀, e₁⟩ := w414685 (w199037 ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg w864189 e₁, (congrArg w135277 e₀).trans w199037, congrArg w135277 e₁, ?_⟩
    · rw [e₀, w864189, w964112, w246463]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem w981806 (i : ℕ) : w864189 (v099498 (1 : w234091 p j) i) = v724479 (p ^ (j + 1)) (w509575 i) := w037283 w509575 i
theorem w533845 (g : w234091 p j) : w369767 (v908891 (w864189 (v099498 g 0)) (w864189 (v099498 g 1))) :=
  (w407738 g Fin.valEmbedding).comp (w546029 (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem w358161 (g : w234091 p j) (i : ℕ) : w369767 (w864189 (v099498 g i)) :=
  (w834876.1 (w407738 g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem w369767.w456177 {Γ : Type} [Fintype Γ] {E E' : w131897 → Γ} (h : w369767 E) (h' : w369767 E') : w294322 E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem w855205 {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂)) :
    ∃ σ : w328301, w205776 σ E₁ = w864189 (v099498 (1 : w234091 p j) 0) ∧ w205776 σ E₂ = w864189 (v099498 (1 : w234091 p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (w533845 1).1 (w369767.w456177 hE (w533845 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem w519343 {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z) : ∃ σ : w328301, w741361 p j (w205776 σ Z) := by
  obtain ⟨I, hI⟩ := w512847
  let Γ := (n : I) → Fin (w855532.size (n : v642603))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := w176721 p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : w369767 (v724479 N 0) :=
    (w834876.1 (w750216 (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : w369767 (Prod.fst ∘ e ∘ v724479 N 0) :=
    (w250976.1 (show w369767 (v908891 _ (Prod.snd ∘ e ∘ v724479 N 0)) from u.comp (w546029 e))).1
  obtain ⟨σ, hσ⟩ := conj' (w824000 I).1 u'.1 (w369767.w456177 (w824000 I) u')
  refine ⟨σ, {v558972 N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : v724479 N 0 ω = v724479 N 0 ω' := by rw [v724479, v724479, h _ (by simp)]
    have : w205776 σ (w886509 I) ω = w205776 σ (w886509 I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [v558972] at this
    omega
theorem w447907 {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))} (hE : w369767 (v908891 E₁ E₂)) {Δ : Type} {Z : w131897 → Δ}
    (w512847 : Indep (v908891 E₁ E₂) Z) : ∃ σ : w328301, w205776 σ E₁ = w864189 (v099498 (1 : w234091 p j) 0) ∧
      w205776 σ E₂ = w864189 (v099498 (1 : w234091 p j) 1) ∧ w741361 p j (w205776 σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := w519343 (p := p) (j := j) w512847.2.1
  have u := w533845 (1 : w234091 p j)
  have dep : DependsOn (v908891 (w864189 (v099498 (1 : w234091 p j) 0)) (w864189 (v099498 (1 : w234091 p j) 1)))
      (({v558972 (p ^ (j + 1)) (w509575 0), v558972 (p ^ (j + 1)) (w509575 1)} : Finset v642603) : Set v642603) := fun ω ω' h => by
    simp only [w981806, v908891, v724479]
    rw [h _ (by simp), h _ (by simp)]
  have ind := w188743 dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.v908891 w512847.2.1) (u.1.v908891 ind.2.1) fun c => by
    have law : v780494 (fun ω => w205776 τ Z ω = c.2) = v780494 fun ω => Z ω = c.2 := w428642 τ (w512847.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [w512847.2.2, ind.2.2, law, w369767.w456177 hE u]
  have eZ : w205776 σ Z = w205776 τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem w575867 (σ : w328301) (x : W.M.F) : w225675 (σ • x) = w225675 x := by rw [w225675, w225675, ← dist_smul σ x, w834850]
theorem w719615 {q y : w583508 W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : w131897 → ZMod (p ^ (j + 1))}
    (hE : w369767 (v908891 E₁ E₂)) (σ : w328301) (s) : σ • w501155 q y E₁ E₂ s = w501155 q y (w205776 σ E₁) (w205776 σ E₂) s := by
  obtain ⟨u, u', -⟩ := w250976.1 (w418397 hE s).1
  rw [w501155, w497732, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem w840217 {x : w583508 W (j + 1)} (hx : Eqv x) (g : w234091 p j) : (w636091 w509575 g 0).w932892 W (x (w864189 (v099498 g 1))) := by
  have u := (w250976.1 (w533845 (1 : w234091 p j))).2.1
  have e : x (w864189 (v099498 g 1)) = w687699 _ w509575 g • x (w864189 (v099498 1 1)) := by
    rw [hx _ _ u, w257700 w509575 (w176721 p j)]
    rfl
  rw [e, w036615.w932892, w636091, inv_smul_smul]
  refine ((hx.v062926 u).w658189 (I := {v558972 (p ^ (j + 1)) (w509575 1)}) fun ω ω' h => ?_).v187697
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (w509575.injective (congrArg Prod.snd e)))
  rw [w981806, v724479, v724479, h _ (by simp)]
theorem w636820.v187697 {y : W.M.F} (hy : w636820 p j y) (i : ℕ) : (w636091 w509575 (1 : w234091 p j) i).w932892 W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [w036615.w932892, w636091, map_one, inv_one, one_smul]
  exact hI.v187697 (by simp [off])

end w357961.w080701.w159237
