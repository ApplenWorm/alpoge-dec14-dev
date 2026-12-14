module
public import P.M53819
public import P.M64185
public import P.M62184

@[expose] public section

noncomputable section
namespace w439130.w966260.v534810.w191466
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.w738162

section Evaluation
variable {γ ι : Type}

theorem w019039 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (w294026 c x P) = w294026 c (k ∘ x) P := by
  simp only [w294026, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

theorem w747662 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (w634623 c x Θ a) = w634623 c (k ∘ x) (k Θ) a := by
  simp only [w634623]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => w019039 k c x P

end Evaluation

theorem w255308 {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic) {b : ℕ}
    (hb : ∀ k, (W.coeff k).totalDegree ≤ b) (n : ℕ) : ∀ (F : Polynomial (MvPolynomial σ ℤ)) (d : ℕ),
      (∀ k, n ≤ k → F.coeff k = 0) → (∀ k, (F.coeff k).totalDegree ≤ d) →
      ∀ k, ((F %ₘ W).coeff k).totalDegree ≤ d + n * b := by
  induction n with
  | zero =>
    intro F d hF _ k
    have zero : F = 0 := Polynomial.ext fun j => hF j (Nat.zero_le j)
    simp [zero]
  | succ n ih =>
    intro F d hF hd k
    by_cases hn : n < W.natDegree
    · rw [(Polynomial.modByMonic_eq_self_iff hW).2]
      · exact (hd k).trans (Nat.le_add_right _ _)
      · rw [Polynomial.degree_eq_natDegree hW.ne_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => hF j (by omega)
    have coeff : ∀ j, (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))).coeff j = F.coeff j -
        if n - W.natDegree ≤ j then W.coeff (j - (n - W.natDegree)) * F.coeff n else 0 := fun j => by
      rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    have w118672 : F %ₘ W = (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))) %ₘ W := by
      rw [Polynomial.sub_modByMonic, Polynomial.self_mul_modByMonic hW, sub_zero]
    rw [w118672]
    refine (ih _ (d + b) (fun j hj => ?_) (fun j => ?_) k).trans (le_of_eq (by ring))
    · rw [coeff, if_pos (by omega)]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show n - (n - W.natDegree) = W.natDegree by omega, hW.coeff_natDegree, one_mul, sub_self]
      · rw [hF j hj, Polynomial.coeff_eq_zero_of_natDegree_lt (p := W) (by omega), zero_mul, sub_zero]
    · rw [coeff]
      refine (totalDegree_sub _ _).trans (max_le ((hd j).trans (Nat.le_add_right _ _)) ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hb _) (hd n)).trans (add_comm b d).le)
      · simp

def w764206 (b : ℕ) : ℕ := 1 + b + b + (b + (2 * b + 1) * b)

variable {γ Φ B : Type} [Fintype Φ] [Fintype B] {s : ℕ}

theorem w604497 {𝓜 : v827334 γ s Φ B} {b : ℕ} (h : w674945 b 𝓜) :
    w201371 𝓜 ≤ w764206 b := by
  obtain ⟨hdl, hW, w298783, -, hP⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun β _ => (hP β).1) 1) hdl.1)
    (Finset.sup_le fun t _ => w255308 𝓜.monic.1 (fun k => (hW.2 k).1) _ _ _
      (fun k hk => ?_) (fun k => ?_) _)
  · have ha := t.2.1.2
    have hd := (w298783 t.1).1
    have hρ := hW.1
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((w298783 t.1).2 _).1
    · simp

theorem w341222 (𝓜 : v827334 γ s Φ B) {g : ℕ} (hg : w201371 𝓜 ≤ g) (c : γ → ℤ) (hc : 𝓜.w165908 c) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : w875186 ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
      (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.v054334 β = M.gen (𝓜.w353116 β)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
        (Θ : TruncatedWittVector p n S), IsUnit (w294026 c T 𝓜.dl) → w634623 c T Θ 𝓜.W = 0 →
        ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
          ∀ f, w294026 c T 𝓜.dl * χ (M.gen f) = w634623 c T Θ (𝓜.el f) := by
  classical
  obtain ⟨-, hinv, w432456, w607761, w424931⟩ := hc (w110237 𝓜 c) (w822183 𝓜 c) (AdjoinRoot.root _) (w531198 𝓜 c)
    (w687680 𝓜 c) (w370256 𝓜 c) (w644655 𝓜 c)
  have hT : (fun i => w531198 𝓜 c (𝓜.fr 𝓜.root i)) = w822183 𝓜 c := funext w432456
  have w133944 : ∀ β, 𝓜.arg (w531198 𝓜 c) β =
      fun o : Option (Fin s) => w531198 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have w700477 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < w201371 𝓜 := by
    unfold w201371; omega
  letI : Algebra ℤ (w110237 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨w110237 𝓜 c, inferInstance,
    { gen := w531198 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      w768924 := 𝓜.w768924
      w947049 := 𝓜.w947049
      step := 𝓜.step
      P := fun β => w294026 c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (w390352 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := w424931 β hβ
        rw [w133944] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [w198108]; exact h1
        · rw [w107375, w198108]; exact h2
        · rw [w107375, w198108]; exact h3
      jac := fun β => w531198 𝓜 c (𝓜.w353116 β) * ∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr β i))
      w075627 := by
        show w531198 𝓜 c (𝓜.w353116 𝓜.root) * ∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [w607761, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← w432456 i]; exact (hinv _).1
      w270071 := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := w424931 β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), w531198 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), w531198 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show w531198 𝓜 c (𝓜.w353116 β) * (∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr β i))) * w531198 𝓜 c (𝓜.u' β) =
          -(w531198 𝓜 c (𝓜.w353116 (𝓜.par β)) * (∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * w531198 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => w531198 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => w531198 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact w753057 _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := w911957 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      w692732 := by simp
      w657911 := ⟨by rw [hT, w198108]; exact w687680 𝓜 c,
        (w390352 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => w294026 c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (w390352 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [w911957, w198108]; exact w426788 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl w547309 => ?_⟩
  · show (w531198 𝓜 c (𝓜.w353116 β) * ∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, w531198 𝓜 c (𝓜.fr β i) =
      w531198 𝓜 c (𝓜.w353116 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (w294026 c X P) = w294026 c T P := fun P =>
      (w019039 (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => w294026 c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (w911957 𝓜 c)) := by
      rw [w911957, hφ]; exact hdl
    obtain ⟨w143137, hφ1⟩ : ∃ w143137 : Localization.Away (w911957 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, w143137 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (w911957 𝓜 c)) (w911957 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (w911957 𝓜 c) hu P⟩
    have w963865 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c))).comp
        (w294026 c X))).eval₂ w143137 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show w143137.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c))).comp (w294026 c X)) =
          w294026 c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact w547309
    obtain ⟨χ, hχ, w712017⟩ : ∃ χ : w110237 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = w143137 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift w143137 Θ w963865, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have w609005 : χ ∘ w822183 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, w822183, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (w531198 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [w432456 i]; exact congrFun w609005 i
    · show w294026 c T 𝓜.dl * χ (w531198 𝓜 c f) = w634623 c T Θ (𝓜.el f)
      rw [← w609005, ← w712017, ← w019039, ← w747662, ← map_mul, w644655]

theorem w450148 (w908336 : ∀ (p : ℕ) [Fact p.Prime], w865998 p (w080701.w702044 p)) (𝓜 : v827334 γ s Φ B) (hs : 0 < s)
    {g c' : ℕ} (hg : w201371 𝓜 ≤ g) (hc' : 1 ≤ c')
    (w725415 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c') {l A : ℕ}
    (𝒜 : w891346 γ Φ B s A)
    (hA : w950545 𝓜 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') (27 * g * s ^ 2 * (4 * c')) 𝒜) (κ : γ → ℤ)
    (hκ : 𝓜.w165908 κ) (p : ℕ) [Fact p.Prime] (hp : 2 * 2 ^ l ≤ p) (w626069 : A < p) :
    ∃ (Q₀ : v129527 (w080701.w702044 p) fun _ : Fin s => 2 ^ l + 1)
      (R : w241067 B s A → v129527 (w080701.w702044 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
      Q₀ ≠ 0 ∧ Q₀ ∈ w271546 p _ _ 1 (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      ∀ f, R f ∈ w271546 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        R f ∈ w271546 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        𝒜.w042895 κ p (2 ^ l + 1) f Q₀ (R f) := by
  obtain ⟨𝒜', _, M, hfr, w432456, w402477, hχ⟩ := w341222 𝓜 hg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, w307765, w382668, w669947⟩ := w908336 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    w725415
  have w527694 : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : w241067 B s A, ∃ R : v129527 (w080701.w702044 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ w271546 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ w271546 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.w042895 κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.w615009 p (w080701.w702044 p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.w891010
        f.v874003 (f.w168884 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have w686919 : f.v874003 = 0 := by simp [w241067.v874003, hk]
        by_cases he : f.w891010 = 0
        · have hN : f.w168884 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [w241067.w168884, hk,      he]
          rw [w686919, hN, zero_mul, he]
          exact (w669947 f.1).1
        · have hN : f.w168884 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.w891010 i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [w241067.w168884, hk,      he]
          rw [w686919, hN]
          refine (w669947 f.1).2.1 f.w891010 ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast w626069
          rw [abs_lt]
          simp only [w241067.w891010]
          constructor <;> linarith [hb.1,   hb.2]
      · have w686919 : f.v874003 = 1 := by simp [w241067.v874003, hk]
        have hN : f.w168884 l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [w241067.w168884, hk]
        rw [w686919, hN]
        exact (w669947 f.1).2.2 f.w891010
    obtain ⟨R, h1, h2, h3⟩ := w005168 𝓜 𝒜 hA κ hκ p M hfr w432456 w402477 (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff w527694.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff w527694.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, w307765, ?_, hR⟩
  refine w606670.2 fun e he => (w606670.1 w382668 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

end w439130.w966260.v534810.w191466
