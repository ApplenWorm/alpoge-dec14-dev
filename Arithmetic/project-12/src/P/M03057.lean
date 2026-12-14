import P.M45938
import P.M86628
import P.M04188
import P.M74198
import P.M88889

noncomputable section

namespace w439130.w208215

open Classical w439130.w469703 w439130.w057554


namespace w067116

def mk (a : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w857264 (a : ℝ) (n : ℤ) : w553964 (mk a n) = a := by simp [w553964, mk]

theorem w318744 (a : ℝ) (n : ℤ) : w875373 (mk a n) = n := by simp [w875373, mk]

theorem w968866 (γ : Γ) (h : γ ≠ 0) : γ = mk (w553964 γ) (w875373 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [mk, w553964, w875373]

theorem v935861 (a b : ℝ) (m n : ℤ) : mk a m * mk b n = mk (a + b) (m + n) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  show toLex ((a, -m) + (b, -n)) = toLex (a + b, -(m + n))
  simp only [Prod.mk_add_mk, neg_add]

theorem w741759 (a : ℝ) (n m : ℤ) : mk a n ^ m = mk (m * a) (m * n) := by
  simp only [mk, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 2
  show toLex (m • (a, -n)) = _
  simp [zsmul_eq_mul]

theorem v568652 (a b : ℝ) (m n : ℤ) : mk a m ≤ mk b n ↔ a < b ∨ a = b ∧ n ≤ m := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem v433296 : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl

theorem v884831 (γ : Γ) (h : w553964 γ = 0) : γ ≤ 1 ↔ 0 ≤ w875373 γ := by
  by_cases h0 : γ = 0
  · subst h0; simp [w875373]
  rw [w968866 γ h0, h, v433296, v568652, w318744]
  simp

theorem w042134 {γ : Γ} (h : γ ≤ 1) : w553964 γ ≤ 0 := by
  by_cases h0 : γ = 0
  · subst h0; simp [w553964]
  rw [w968866 γ h0, v433296, v568652] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w225754 {γ : Γ} (h0 : γ ≠ 0) (h1 : w553964 γ = 0) (h2 : w875373 γ = 0) : γ = 1 := by
  rw [w968866 γ h0, h1, h2, v433296]

theorem w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  rw [w968866 a ha, w968866 b hb, v935861, w318744, w318744, w318744]

theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  rw [w968866 a ha, w968866 b hb, v935861, w857264, w857264, w857264]

theorem w650987 {γ γ' : Γ} (len : ℝ) (hg0 : γ ≠ 0) (h1 : w875373 γ' = -w875373 γ)
    (h2 : w553964 γ' = w553964 γ - len * w875373 γ) (h3 : γ ≤ 1 ↔ γ' ≤ 1) (h : γ < 1) : γ' < 1 := by
  refine lt_of_le_of_ne (h3.1 h.le) fun he => ?_
  have hl : w553964 γ' = 0 := by rw [he, v433296, w857264]
  have ho : w875373 γ' = 0 := by rw [he, v433296, w318744]
  have w088828 : w875373 γ = 0 := by omega
  have hlg : w553964 γ = 0 := by rw [w088828] at h2; simp at h2; linarith
  exact (ne_of_lt h) (w225754 hg0 hlg w088828)

end w067116

namespace w067116

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]

theorem v179990 {u : Valuation F Γ} (hu : w877358 (PadicAlgCl 2) u) (r : PadicAlgCl 2) :
    u (algebraMap (PadicAlgCl 2) F r) ≤ 1 :=
  (v884831 _ (hu.1 _)).2 (hu.2 r).ge

theorem w129093 {u : Valuation F Γ} (hu : w877358 (PadicAlgCl 2) u) {g : F} (hg : g ≠ 0)
    (h : w875373 (u g) = 0) : u g = 1 := by
  rw [w968866 _ ((Valuation.ne_zero_iff u).2 hg), hu.1, h, v433296]

theorem w628129 {D : Derivation (PadicAlgCl 2) F F} (hF : v078632 D) {u : Valuation F Γ}
    (hu : w877358 (PadicAlgCl 2) u) {π : F} (hπ : w875373 (u π) = 1) (g : F) (hg : D g ≠ 0) :
    w875373 (u g) - 1 ≤ w875373 (u (D g)) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have w452736 : π ≠ 0 := by rintro rfl; simp [w875373] at hπ
  have w682404 : u π = mk 0 1 := by rw [w968866 _ ((Valuation.ne_zero_iff u).2 w452736), hu.1, hπ]
  set k := w875373 (u g) with hk
  have w046248 : u g = mk 0 k := by rw [w968866 _ ((Valuation.ne_zero_iff u).2 hg0), hu.1]
  set h := g * π ^ (-k) with hh
  have w633118 : u h = 1 := by
    rw [hh, map_mul, map_zpow₀, w046248, w682404, w741759, v935861, v433296]
    simp
  have w954294 : u (D h) ≤ 1 := hF.reg u hu h w633118.le
  have w165953 : u (D π) ≤ 1 := hF.reg u hu π (by rw [w682404, v433296, v568652]; simp)
  have hgh : g = h * π ^ k := by
    rw [hh, mul_assoc, ← zpow_add₀ w452736]; simp
  have w759487 : π * D g = (k : F) * h * π ^ k * D π + π * π ^ k * D h := by
    rw [hgh, Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ w452736]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field_simp
  have hpk : u (π ^ k) = u g := by rw [map_zpow₀, w682404, w741759, w046248]; simp
  have w860707 : u (k : F) ≤ 1 := by
    rw [show (k : F) = algebraMap (PadicAlgCl 2) F (k : PadicAlgCl 2) by simp]
    exact v179990 hu _
  have hle : u (π * D g) ≤ u g := by
    rw [w759487]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_mul, w633118, hpk]
      calc u (k : F) * 1 * u g * u (D π) ≤ 1 * 1 * u g * 1 := by gcongr
        _ = u g := by simp
    · rw [map_mul, map_mul, hpk]
      calc u π * u g * u (D h) ≤ 1 * u g * 1 := by
            gcongr
            rw [w682404, v433296, v568652]; simp
        _ = u g := by simp
  have w105040 : u (D g) = mk 0 (w875373 (u (D g))) := by
    have := w968866 _ ((Valuation.ne_zero_iff u).2 hg)
    rwa [hu.1] at this
  rw [map_mul, w682404, w105040, w046248, v935861, v568652] at hle
  rcases hle with h1 | ⟨_, h1⟩
  · simp at h1
  · omega

theorem w494408 {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : v930451 D z c)
    (a ρ x y : PadicAlgCl 2) (hxy : ‖x‖ ≤ ‖y‖) :
    H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F y) := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (norm_le_zero_iff.mp (by simpa using hxy))
  have h1 : H.v a ρ (algebraMap (PadicAlgCl 2) F x) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hx)
  have h2 : H.v a ρ (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  rw [w968866 _ h1, w968866 _ h2, H.real, H.real, H.norm, H.norm, v568652]
  rcases (Real.log_le_log (norm_pos_iff.2 hx) hxy).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

variable {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}

theorem w657947 (hF : v078632 D) {base base' : Set F} (hb : base ⊆ base')
    {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base' T) (e : Σ x, (N.S x).Dir)
    (h : A.w682111 base' (N.src e) ((N.S e.1).w e.2)) : (N.S e.1).v810589 base e.2 := by
  obtain ⟨P, hP, hw⟩ := h
  have w618899 : ∀ b ∈ P, w877358 (PadicAlgCl 2) ((A.H (N.src e).1).u b) := fun b hb =>
    ((A.H (N.src e).1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl 2) F :=
    { carrier := {g | ∀ b ∈ P, (A.H (N.src e).1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      add_mem' := fun {x y} hx hy b hb =>
        (Valuation.map_add _ _ _).trans (max_le (hx b hb) (hy b hb))
      algebraMap_mem' := fun r b hb => v179990 (w618899 b hb) r }
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩,
    fun g hg => ⟨fun b hb => ?_, fun b hb => ?_, hw g hg⟩⟩
  · exact (v884831 _ ((w618899 b hb).1 g)).2 ((hP b hb).2 g (hb' hg)).ge
  · by_cases hg0 : g = 0
    · simp [hg0]
    rw [map_inv₀, w129093 (w618899 b hb) hg0 ((hP b hb).2 g (hb' hg)), inv_one]
  · exact hF.reg _ (w618899 b hb) g (hg b hb)
  · rw [(N.w617739 e).2.1]
    exact (A.H (N.src e).1).w012600 _ b g (hP b hb).1 (hg b hb)
where hb' {g : F} (hg : g ∈ base) : g ∈ base' := hb hg

end
end w067116

namespace w067116
section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F
section w290733
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem w733006 (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem w747744 (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, w733006, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, w733006, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, w733006, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, w733006, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, w733006, norm_neg, pow_zero, mul_one] at this

theorem w044423 (w : Valuation F Γ) (hN : v468383 K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - ι r) = w (ι m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push_neg at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w (ι r) ≤ w (ι 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem w793467 (w : Valuation F Γ) (hN : v468383 K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have w728137 : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, w733006]
    | cons r s ih =>
      obtain ⟨m, hm1, w304552⟩ := ih
      obtain ⟨m', w293533, w741462⟩ := w044423 w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, w747744, norm_mul, w293533, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [w304552, w741462]
  obtain ⟨m, w860464, h2'⟩ := w728137 P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, w733006, norm_mul, w860464]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem w324983 (w : Valuation F Γ) (hN : v468383 K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ v878938 K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := w793467 w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [w733006, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [w733006, one_pow, mul_one] at this
    rw [hm]; exact this
end w290733

end
end w067116

namespace w067116

section
variable {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2}
  {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}

theorem w164209 {w982453 : (F → F) → Set F} {base' : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (hF : v078632 D) (hT : ∀ σ, w982453 ((A.H σ.1).δ σ.2) ⊆ T σ) (N : v394223 A base' T)
    (e : Σ x, (N.S x).Dir) (h : A.w222322 (T (N.src e)) (N.src e) ((N.S e.1).w e.2)) :
    (N.S e.1).v728938 (w982453 ((N.S e.1).δ e.2)) 0 e.2 := by
  obtain ⟨hIn, hT'⟩ := h
  obtain ⟨w618899, hπ⟩ := (A.H (N.src e).1).place (N.src e).2 hIn
  refine ⟨(A.H (N.src e).1).u (N.src e).2, w618899.1, w618899.2, fun g hg => ⟨fun h0 => ?_, ?_⟩,
    fun g => ?_, ?_⟩
  · exact (v884831 _ (w618899.1 _)).1 (hF.reg _ w618899 g ((v884831 _ (w618899.1 _)).2 h0))
  · have := w628129 hF w618899 hπ g hg
    omega
  · rw [(N.w617739 e).2.1]
    exact ((A.H (N.src e).1).centre _ g hIn).1
  · rw [(N.w617739 e).2.1]
    exact fun g hg => ⟨(hT' g (hT _ hg)).1, (hT' g (hT _ hg)).2.1⟩

def w040329 (hF : v078632 D) {base base' : Set F} (hb : base ⊆ base') {w982453 : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, w982453 ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : v394223 A base' T) : Complex 2 (PadicAlgCl 2) F D base w982453 where
  V := N.V
  finite := N.finite
  root := N.root
  S := N.S
  Edge := N.Edge
  symm := N.symm
  kinds := fun x d => by
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (w657947 hF hb N ⟨x, d⟩ h))
    · exact Or.inr (Or.inr ⟨0, le_rfl, w164209 hF hT N ⟨x, d⟩ h⟩)
  edge := fun e e' hE => by
    obtain ⟨hs, len, hlen, hg⟩ := N.edge e e' hE
    have h1 := (N.w617739 e).2.1
    have h2 := (N.w617739 e').2.1
    refine ⟨by rw [h1, h2, hs], len, hlen, fun g hg' => hg g (hT _ ?_)⟩
    rw [h1] at hg'
    exact hg'
  conn := N.conn

theorem w995440 {base base' : Set F} (hb : base ⊆ base') {w982453 : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, w982453 ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : v394223 A base' T) (u : Valuation F Γ) (hu : w877358 (PadicAlgCl 2) u)
    (hbu : ∃ g ∈ base, w875373 (u g) ≠ 0) : ∃ x d, w494574 2 (PadicAlgCl 2) (w982453 ((N.S x).δ d)) ((N.S x).w d)
      ((N.S x).δ d) u := by
  obtain ⟨g, hg, w088828⟩ := hbu
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, w088828⟩
  have w573381 : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have w618899 := ((A.H i).place a hIn).1
  have hg0 : g ≠ 0 := by rintro rfl; simp [w875373] at w088828
  have w209328 : w875373 ((A.H i).u a g) ≠ 0 := by
    intro h0
    have h1 := w129093 w618899 hg0 h0
    have h2 : u g ≤ 1 := (hiff g).2 h1.le
    have h3 : u g⁻¹ ≤ 1 := (hiff g⁻¹).2 (by rw [map_inv₀, h1, inv_one])
    have h4 : 0 ≤ w875373 (u g) := (v884831 _ (hu.1 _)).1 h2
    have h5 : 0 ≤ w875373 (u g⁻¹) := (v884831 _ (hu.1 _)).1 h3
    have w911673 : u g * u g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
    rw [w968866 _ ((Valuation.ne_zero_iff u).2 hg0), w968866 _ ((Valuation.ne_zero_iff u).2
      (inv_ne_zero hg0)), v935861, v433296] at w911673
    have h7 := congrArg w875373 w911673
    rw [w318744, w318744] at h7
    omega
  obtain ⟨e, w671154, w890221⟩ := N.marks i a hIn ⟨g, hb hg, w209328⟩
  have hδ : (N.S e.1).δ e.2 = (A.H i).δ a := by rw [(N.w617739 e).2.1, w671154]
  have w815496 := (N.w617739 e).1
  rw [w671154] at w815496
  refine ⟨e.1, e.2, ?_⟩
  rw [hδ]
  refine ⟨fun g hg => ⟨fun hw => (hiff g).2 ((w890221.2 g (hT (i, a) hg)).2.1 hw),
    fun c hc hlt => (w890221.2 g (hT (i, a) hg)).2.2 c hc (w573381.lt_one_iff_lt_one.1 hlt)⟩, ?_⟩
  intro g c hc hlt
  obtain ⟨t', ht', hnorm⟩ := ((A.H i).centre a g hIn).2 c hc (w573381.lt_one_iff_lt_one.1 hlt)
  refine ⟨t', w573381.lt_one_iff_lt_one.2 ht', ?_⟩
  rw [(A.H i).w220534 a c, ← map_sub, show ((2 : ℕ) : F) = algebraMap (PadicAlgCl 2) F ((2 : ℕ) : PadicAlgCl 2) from (map_natCast _ 2).symm,
    ← map_mul, ← map_mul]
  refine w815496.2.2 _ _ fun ρ _ => w494408 (A.H i).tov930451 a ρ _ _ ?_
  rw [norm_mul]
  exact hnorm

def v537254 (hF : v078632 D) {base base' : Set F} (hb : base ⊆ base') {w982453 : (F → F) → Set F}
    {T : A.I × PadicAlgCl 2 → Set F} (hT : ∀ σ, w982453 ((A.H σ.1).δ σ.2) ⊆ T σ)
    (N : v394223 A base' T) : Core (w040329 hF hb hT N) where
  core := N.core
  up := N.up
  w694462 := N.w694462
  height := N.height
  side := fun e e' hE => by
    rcases N.side e e' hE with h | h | ⟨h1, h2, h3, _, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
  full := fun g hg h hh hD => N.full g (hb hg) h (hb hh) hD
  marks := fun u hu hbu => w995440 hb hT N u hu hbu

end

theorem w499927 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    {c : PadicAlgCl 2} (hw : w ∈ v878938 (PadicAlgCl 2) (algebraMap (PadicAlgCl 2) F c)) : False := by
  have h := hw.2 (Polynomial.X - Polynomial.C c)
  have h1 : (1 : ℕ) ∈ (Polynomial.X - Polynomial.C c).support := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
    simp
  have h2 := Finset.le_sup (f := fun n => w (algebraMap (PadicAlgCl 2) F
    ((Polynomial.X - Polynomial.C c).coeff n))) h1
  rw [← h] at h2
  simp [Polynomial.coeff_X_one, Polynomial.coeff_C] at h2

end w067116

namespace w067116

def lam {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : v895175 2 (PadicAlgCl 2) F D) (s t : F) (k : ℕ) : ℝ :=
  w553964 (S.w579066 s) - k * max 0 (w553964 (S.w579066 t))

def w733592 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {D : Derivation (PadicAlgCl 2) F F}
    (S : v895175 2 (PadicAlgCl 2) F D) (t : F) : Prop :=
  S.w579066 t = 1 ∧ ∀ c : PadicAlgCl 2, ¬ S.w579066 (t - algebraMap (PadicAlgCl 2) F c) < 1

theorem w385647 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T) (x : N.V)
    (c c' : PadicAlgCl 2) (h : ‖c‖ ≤ ‖c'‖) :
    (N.S x).w579066 (algebraMap (PadicAlgCl 2) F c) ≤ (N.S x).w579066 (algebraMap (PadicAlgCl 2) F c') := by
  refine w997937 (N.S x) (N.up x) ?_
  exact (N.w617739 ⟨x, N.up x⟩).1.2.2 _ _ fun ρ _ =>
    w494408 (A.H (N.src ⟨x, N.up x⟩).1).tov930451 _ ρ _ _ h

theorem w156180 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T) (x : N.V)
    (m : PadicAlgCl 2) (hm : ‖m‖ < 1) :
    (N.S x).w579066 (algebraMap (PadicAlgCl 2) F m) < 1 := by
  have h2 : (0 : ℝ) < ‖(2 : PadicAlgCl 2)‖ := norm_pos_iff.2 two_ne_zero
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h2 hm
  have hle := w385647 N x (m ^ k) 2 (by rw [norm_pow]; exact hk.le)
  have hs := (N.S x).small
  replace hs : (N.S x).w579066 (algebraMap (PadicAlgCl 2) F 2) < 1 := by
    rw [map_ofNat]; simpa using hs
  have w462571 : (N.S x).w579066 (algebraMap (PadicAlgCl 2) F m) ^ k < 1 := by
    rw [← map_pow, ← map_pow]; exact lt_of_le_of_lt hle hs
  by_contra hc
  exact (not_lt.2 (one_le_pow_of_one_le' (not_lt.1 hc) k)) w462571

theorem w083518 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T) (x : N.V) :
    v468383 (PadicAlgCl 2) (N.S x).w579066 := by
  intro c c'
  refine ⟨fun h => ?_, w385647 N x c c'⟩
  by_contra hlt'
  have hlt : ‖c'‖ < ‖c‖ := lt_of_not_ge hlt'
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hm : ‖c' / c‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hc)]; exact hlt
  have h1 := w156180 N x _ hm
  have hw : (N.S x).w579066 (algebraMap (PadicAlgCl 2) F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hc)
  have e : algebraMap (PadicAlgCl 2) F c' =
      algebraMap (PadicAlgCl 2) F (c' / c) * algebraMap (PadicAlgCl 2) F c := by
    rw [← map_mul, div_mul_cancel₀ _ hc]
  rw [e, map_mul] at h
  have := mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hw)
  rw [one_mul] at this
  exact absurd h (not_le.2 this)

theorem w095953 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : v420879 l D)
    {s : A.I × PadicAlgCl 2} {w : Valuation F Γ} (hR : A.v977017 s w) {x y : PadicAlgCl 2}
    (h : ‖x‖ ≤ ‖y‖) : w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
  hR.2.2 _ _ fun ρ _ => w494408 (A.H s.1).tov930451 s.2 ρ x y h

theorem w900321 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {w : Valuation F Γ}
    (hs : ∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1)
    {x y : PadicAlgCl 2} (h : ‖x‖ < ‖y‖) :
    w (algebraMap (PadicAlgCl 2) F x) < w (algebraMap (PadicAlgCl 2) F y) := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg x))
  have h1 : ‖x / y‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hy)]; exact h
  have h2 : w (algebraMap (PadicAlgCl 2) F y) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hy)
  have e : algebraMap (PadicAlgCl 2) F x =
      algebraMap (PadicAlgCl 2) F (x / y) * algebraMap (PadicAlgCl 2) F y := by
    rw [← map_mul, div_mul_cancel₀ _ hy]
  rw [e, map_mul]
  calc _ < 1 * w (algebraMap (PadicAlgCl 2) F y) :=
        mul_lt_of_lt_one_left (zero_lt_iff.2 h2) (hs _ h1) |>.trans_eq (one_mul _).symm
    _ = _ := one_mul _

theorem w444127 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  rw [w968866 γ h, ← zpow_natCast, w741759, w318744, w318744]

theorem w638547 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hn
  exact (not_lt.2 (mul_le_mul_of_nonneg_right (not_lt.1 hn) zero_le)) h

theorem w480596 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, w875373 (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F}
    (hx : w875373 (w x) ≠ 0) {R : Polynomial (PadicAlgCl 2)} (hR : R ≠ 0) :
    ∃ i ∈ R.support, w (Polynomial.aeval x R - algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) <
      w (algebraMap (PadicAlgCl 2) F (R.coeff i) * x ^ i) := by
  have hx0 : w x ≠ 0 := by
    intro h
    rw [h] at hx
    exact hx (by simp [w875373])
  have w713276 : ∀ n ∈ R.support, w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n) ≠ 0 := by
    intro n hn
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2
      ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 hn))) (pow_ne_zero _ hx0)
  have w088828 : ∀ n ∈ R.support,
      w875373 (w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n)) = n * w875373 (w x) := by
    intro n hn
    have ha := (Valuation.ne_zero_iff w).2
      ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 (Polynomial.mem_support_iff.1 hn))
    rw [map_mul, map_pow, w295601 ha (pow_ne_zero _ hx0), h0, w444127 hx0, zero_add]
  obtain ⟨i, hi, hmax⟩ := R.support.exists_max_image
    (fun n => w (algebraMap (PadicAlgCl 2) F (R.coeff n) * x ^ n))
    (Polynomial.support_nonempty.2 hR)
  refine ⟨i, hi, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    ← Finset.sum_erase_eq_sub hi]
  refine Valuation.map_sum_lt w (w713276 i hi) fun n hn => lt_of_le_of_ne
    (hmax n (Finset.mem_of_mem_erase hn)) fun he => (Finset.ne_of_mem_erase hn) ?_
  have := congrArg w875373 he
  rw [w088828 n (Finset.mem_of_mem_erase hn), w088828 i hi] at this
  exact_mod_cast mul_right_cancel₀ hx this

theorem w700142 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) :
    w (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0)) < 1 := by
  have e : MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0) =
      ∑ m ∈ B.support.erase 0,
        algebraMap (PadicAlgCl 2) F (B.coeff m) * m.prod fun k n => x k ^ n := by
    nth_rewrite 1 [B.as_sum]
    rw [map_sum]
    simp only [MvPolynomial.aeval_monomial]
    by_cases h0 : (0 : Fin 3 →₀ ℕ) ∈ B.support
    · rw [Finset.sum_erase_eq_sub h0, Finsupp.prod_zero_index, mul_one]
    · have : B.coeff 0 = 0 := by simpa using h0
      rw [this, map_zero, sub_zero, Finset.erase_eq_of_notMem h0]
  rw [e]
  refine Valuation.map_sum_lt w one_ne_zero fun m hm => ?_
  have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.2 hm0
  have hp : w (m.prod fun k n => x k ^ n) < 1 := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hk, map_mul, map_prod]
    have h1 : ∏ j ∈ m.support.erase k, w (x j ^ m j) ≤ 1 :=
      Finset.prod_le_one fun j _ => by rw [map_pow]; exact pow_le_one' (hx j).le _
    have h2 : w (x k ^ m k) < 1 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hk)
      rw [hn, pow_succ, map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' (hx k).le _)) (hx k)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle _ (hB m))) hp

theorem w252842 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (hle : ∀ c : PadicAlgCl 2, ‖c‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F c) ≤ 1)
    (w313712 : ∀ c : PadicAlgCl 2, ‖c‖ = 1 → w (algebraMap (PadicAlgCl 2) F c) = 1)
    {x : Fin 3 → F} (hx : ∀ k, w (x k) < 1) {A B : MvPolynomial (Fin 3) (PadicAlgCl 2)}
    (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B) ≤ 1 ∧
    w (MvPolynomial.aeval x A / MvPolynomial.aeval x B -
      algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0)) < 1 := by
  have hA' := w700142 w hle hx hA
  have hB' := w700142 w hle hx hB
  have hb : w (algebraMap (PadicAlgCl 2) F (B.coeff 0)) = 1 := w313712 _ hB0
  have w434634 : w (MvPolynomial.aeval x B) = 1 :=
    (Valuation.map_eq_of_sub_lt w (by rwa [hb])).trans hb
  have w452276 : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, map_zero] at w434634
    exact zero_ne_one w434634
  have w055743 : B.coeff 0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hB0
    exact zero_ne_one hB0
  have w021028 : algebraMap (PadicAlgCl 2) F (B.coeff 0) ≠ 0 := (map_ne_zero _).2 w055743
  have ha : w (algebraMap (PadicAlgCl 2) F (A.coeff 0)) ≤ 1 := hle _ (hA 0)
  refine ⟨?_, ?_⟩
  · rw [map_div₀, w434634, div_one]
    have e : MvPolynomial.aeval x A = (MvPolynomial.aeval x A -
        algebraMap (PadicAlgCl 2) F (A.coeff 0)) + algebraMap (PadicAlgCl 2) F (A.coeff 0) := by
      ring
    rw [e]
    exact Valuation.map_add_le w hA'.le ha
  · have e : MvPolynomial.aeval x A / MvPolynomial.aeval x B -
        algebraMap (PadicAlgCl 2) F (A.coeff 0 / B.coeff 0) =
        ((MvPolynomial.aeval x A - algebraMap (PadicAlgCl 2) F (A.coeff 0)) *
          algebraMap (PadicAlgCl 2) F (B.coeff 0) - algebraMap (PadicAlgCl 2) F (A.coeff 0) *
          (MvPolynomial.aeval x B - algebraMap (PadicAlgCl 2) F (B.coeff 0))) /
        (MvPolynomial.aeval x B * algebraMap (PadicAlgCl 2) F (B.coeff 0)) := by
      rw [map_div₀]
      field_simp
      ring
    rw [e, map_div₀, map_mul, w434634, hb, mul_one, div_one]
    refine Valuation.map_sub_lt w ?_ ?_
    · rw [map_mul, hb, mul_one]
      exact hA'
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hB'

theorem w347393 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : v930451 D z c)
    {a ρ : PadicAlgCl 2} (hρ : w668408 c a ρ) (P : Polynomial (PadicAlgCl 2)) {n : ℕ}
    (hn : n ∈ P.support) : H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n)) ≤
      H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) := by
  rw [H.w290733 a ρ hρ P]
  exact Finset.le_sup (f := fun n => H.v a ρ (algebraMap (PadicAlgCl 2) F (P.coeff n))) hn

theorem w808992 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {z : F} {c : PadicAlgCl 2} (H : v930451 D z c)
    {a ρ : PadicAlgCl 2} (hρ : w668408 c a ρ) (P : Polynomial (PadicAlgCl 2)) (t : PadicAlgCl 2)
    (h : ∀ n, ‖P.coeff n‖ ≤ ‖t‖) : H.v a ρ (Polynomial.aeval ((z - algebraMap (PadicAlgCl 2) F a) /
        algebraMap (PadicAlgCl 2) F ρ) P) ≤ H.v a ρ (algebraMap (PadicAlgCl 2) F t) := by
  rw [H.w290733 a ρ hρ P]
  exact Finset.sup_le fun n _ => w494408 H a ρ _ _ (h n)

theorem w070966 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, w875373 (w (algebraMap (PadicAlgCl 2) F c)) = 0) {x : F} (hx : w x ≠ 0)
    {p : PadicAlgCl 2} (hp : p ≠ 0) (n : ℕ) :
    w875373 (w (algebraMap (PadicAlgCl 2) F p * x ^ n)) = n * w875373 (w x) := by
  have ha := (Valuation.ne_zero_iff w).2 ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hp)
  rw [map_mul, map_pow, w295601 ha (pow_ne_zero _ hx), h0, w444127 hx, zero_add]

theorem w082170 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] (w : Valuation F Γ)
    (h0 : ∀ c : PadicAlgCl 2, w875373 (w (algebraMap (PadicAlgCl 2) F c)) = 0)
    (hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y))
    {z g u : F} {a u0 c : PadicAlgCl 2} {P Q : Polynomial (PadicAlgCl 2)}
    (w088828 : w875373 (w (z - algebraMap (PadicAlgCl 2) F a)) ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (e : g * Polynomial.aeval z Q = u * Polynomial.aeval z P)
    (hu0 : w (u - algebraMap (PadicAlgCl 2) F u0) < 1) (hu : w u = 1)
    (hc1 : w (algebraMap (PadicAlgCl 2) F c) = 1)
    (hc : w (g - algebraMap (PadicAlgCl 2) F c) < 1) :
    ∃ i ∈ (Polynomial.taylor a P).support,
      ‖c - u0 * (Polynomial.taylor a P).coeff i / (Polynomial.taylor a Q).coeff i‖ < 1 := by
  set x := z - algebraMap (PadicAlgCl 2) F a with hx
  have hx0 : w x ≠ 0 := fun h => w088828 (by rw [h]; simp [w875373])
  have ht : ∀ R : Polynomial (PadicAlgCl 2),
      Polynomial.aeval z R = Polynomial.aeval x (Polynomial.taylor a R) := by
    intro R
    rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
    simp [hx]
  have hP' : Polynomial.taylor a P ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  have hQ' : Polynomial.taylor a Q ≠ 0 := by rwa [Ne, Polynomial.taylor_eq_zero]
  obtain ⟨i, hi, hPi⟩ := w480596 w h0 w088828 hP'
  obtain ⟨j, hj, w871645⟩ := w480596 w h0 w088828 hQ'
  have hp0 := Polynomial.mem_support_iff.1 hi
  have w190203 := Polynomial.mem_support_iff.1 hj
  rw [ht P, ht Q] at e
  set p := (Polynomial.taylor a P).coeff i with hp
  set q := (Polynomial.taylor a Q).coeff j with hq
  set w028937 := Polynomial.aeval x (Polynomial.taylor a P) with hPx
  set w430436 := Polynomial.aeval x (Polynomial.taylor a Q) with hQx
  have w403388 : w w028937 = w (algebraMap (PadicAlgCl 2) F p * x ^ i) := Valuation.map_eq_of_sub_lt w hPi
  have w715335 : w w430436 = w (algebraMap (PadicAlgCl 2) F q * x ^ j) := Valuation.map_eq_of_sub_lt w w871645
  have hw0 : w (algebraMap (PadicAlgCl 2) F u0) = 1 := by
    rw [← hu]
    exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap, hu]; exact hu0)
  have hg1 : w g = 1 := by
    rw [← hc1]
    exact Valuation.map_eq_of_sub_lt w (by rwa [hc1])
  have w920957 : w (algebraMap (PadicAlgCl 2) F p * x ^ i) =
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    have h := congrArg w e
    rw [map_mul, map_mul, hg1, hu, one_mul, one_mul, w403388, w715335] at h
    exact h.symm
  obtain rfl : j = i := by
    have h := congrArg w875373 w920957
    rw [w070966 w h0 hx0 hp0, w070966 w h0 hx0 w190203] at h
    exact_mod_cast (mul_right_cancel₀ w088828 h).symm
  have hm0 : w (algebraMap (PadicAlgCl 2) F q * x ^ j) ≠ 0 := by
    rw [map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 w190203)) (pow_ne_zero _ hx0)
  have hpos := zero_lt_iff.2 hm0
  have w828210 : algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j =
      algebraMap (PadicAlgCl 2) F c * (algebraMap (PadicAlgCl 2) F q * x ^ j - w430436) +
      (algebraMap (PadicAlgCl 2) F c - g) * w430436 + (g * w430436 - u * w028937) +
      (u - algebraMap (PadicAlgCl 2) F u0) * w028937 +
      algebraMap (PadicAlgCl 2) F u0 * (w028937 - algebraMap (PadicAlgCl 2) F p * x ^ j) := by
    rw [map_sub, map_mul, map_mul]
    ring
  have hlt : w (algebraMap (PadicAlgCl 2) F (c * q - u0 * p) * x ^ j) <
      w (algebraMap (PadicAlgCl 2) F q * x ^ j) := by
    rw [w828210, e, sub_self, add_zero]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_) ?_
    · rw [map_mul, hc1, one_mul, Valuation.map_sub_swap]
      exact w871645
    · rw [map_mul, w715335, Valuation.map_sub_swap]
      exact mul_lt_of_lt_one_left hpos hc
    · rw [map_mul, w403388, w920957]
      exact mul_lt_of_lt_one_left hpos hu0
    · rw [map_mul, hw0, one_mul, ← w920957]
      exact hPi
  rw [map_mul, map_mul] at hlt
  have h1 := w638547 hlt
  have h2 : ‖c * q - u0 * p‖ < ‖q‖ := by
    by_contra hn
    exact (not_lt.2 (hle _ _ (not_lt.1 hn))) h1
  refine ⟨j, hi, ?_⟩
  have e2 : c - u0 * p / q = (c * q - u0 * p) / q := by field_simp
  rw [e2, norm_div, div_lt_one (norm_pos_iff.2 w190203)]
  exact h2

theorem w876060 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : v420879 l D)
    (hA : A.w514595) (s : A.I × PadicAlgCl 2) (g : F) :
    ∃ S : Finset (PadicAlgCl 2), ∀ w : Valuation F Γ, A.v977017 s w →
      (∀ c : PadicAlgCl 2, w875373 (w (algebraMap (PadicAlgCl 2) F c)) = 0) →
      (∀ c : PadicAlgCl 2, ‖c‖ < 1 → w (algebraMap (PadicAlgCl 2) F c) < 1) →
      (∀ h, w h ≤ 1 → ∃ c : PadicAlgCl 2, w (h - algebraMap (PadicAlgCl 2) F c) < 1) →
      w g ≤ 1 → ∀ c : PadicAlgCl 2, w (g - algebraMap (PadicAlgCl 2) F c) < 1 →
      ∃ c' ∈ S, ‖c - c'‖ < 1 ∧ w (g - algebraMap (PadicAlgCl 2) F c') < 1 := by
  classical
  obtain ⟨η, Φ, hE, w261015, w895930⟩ := hA s.1
  have w333658 : A.z s.1 ≠ 0 := fun h => hE.free (h ▸ isAlgebraic_zero)
  have hPz : ∀ R : Polynomial (PadicAlgCl 2), R ≠ 0 → Polynomial.aeval (A.z s.1) R ≠ 0 :=
    fun R hR h => hE.free ⟨R, hR, h⟩
  by_cases hg : g = 0
  · refine ⟨{0}, fun w hR _ hs _ _ c hc => ⟨0, Finset.mem_singleton_self _, ?_, ?_⟩⟩
    · rw [sub_zero]
      by_contra hn
      have h1 := w095953 A hR (x := 1) (y := c) (by simpa using not_lt.1 hn)
      rw [hg, zero_sub, Valuation.map_neg] at hc
      rw [map_one, map_one] at h1
      exact (lt_irrefl _) (lt_of_le_of_lt h1 hc)
    · simp [hg]
  obtain ⟨P, Q, -, hP0, w307765, hu, hu'⟩ := w895930 g hg
  obtain ⟨A1, w971503, hA1, hB1, w127249, he1⟩ := hu
  obtain ⟨A2, w643057, hA2, w347809, w488405, w441559⟩ := hu'
  refine ⟨insert 0 ((Polynomial.taylor s.2 P).support.image fun i => A1.coeff 0 / w971503.coeff 0 *
    (Polynomial.taylor s.2 P).coeff i / (Polynomial.taylor s.2 Q).coeff i), ?_⟩
  intro w hR h0 hs hres hg1 c hc
  have hle : ∀ x y : PadicAlgCl 2, ‖x‖ ≤ ‖y‖ →
      w (algebraMap (PadicAlgCl 2) F x) ≤ w (algebraMap (PadicAlgCl 2) F y) :=
    fun x y h => w095953 A hR h
  have w399561 : ∀ x : PadicAlgCl 2, ‖x‖ ≤ 1 → w (algebraMap (PadicAlgCl 2) F x) ≤ 1 :=
    fun x h => by simpa using hle x 1 (by simpa using h)
  have w313712 : ∀ x : PadicAlgCl 2, ‖x‖ = 1 → w (algebraMap (PadicAlgCl 2) F x) = 1 :=
    fun x h => le_antisymm (w399561 x h.le) (by simpa using hle 1 x (by simp [h]))
  by_cases hc1 : ‖c‖ < 1
  · refine ⟨0, Finset.mem_insert_self _ _, by simpa using hc1, ?_⟩
    rw [map_zero, sub_zero]
    have e : g = (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F c := by ring
    rw [e]
    exact Valuation.map_add_lt w hc (hs c hc1)
  have hwc : w (algebraMap (PadicAlgCl 2) F c) = 1 := by
    have h1 : w 1 ≤ w (algebraMap (PadicAlgCl 2) F c) := by simpa using hle 1 c (by simpa using hc1)
    have w783857 : w g = w (algebraMap (PadicAlgCl 2) F c) :=
      Valuation.map_eq_of_sub_lt w (lt_of_lt_of_le (by simpa using hc) h1)
    refine w313712 c (le_antisymm (not_lt.1 fun h => ?_) (by simpa using hc1))
    have h2 := w900321 hs (x := 1) (y := c) (by simpa using h)
    rw [map_one, map_one, ← w783857] at h2
    exact (not_lt.2 hg1) h2
  obtain ⟨w873201, w401770⟩ : ∃ ρ, w668408 (A.c s.1) s.2 ρ := by
    by_contra hn
    have h1 := hR.2.2 1 0 fun ρ hρ => absurd ⟨ρ, hρ⟩ hn
    simp at h1
  have hodd := hR.2.1
  have w088828 : w875373 (w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2)) ≠ 0 := fun h => by
    rw [h] at hodd
    simp at hodd
  have w350689 : ‖s.2‖ < 1 := by
    rcases hR.1 with h | h
    · exact h.1
    · simp [h]
  have hza : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) < 1 := by
    have h1 : w (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) ≤ w 1 := hR.2.2 _ _ fun ρ hρ => by
      have e : A.z s.1 - algebraMap (PadicAlgCl 2) F s.2 = Polynomial.aeval
          ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
          (Polynomial.C ρ * Polynomial.X) := by
        simp [mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
      rw [e, ← map_one (algebraMap (PadicAlgCl 2) F)]
      refine w808992 (A.H s.1).tov930451 hρ _ 1 fun n => ?_
      rw [Polynomial.coeff_C_mul_X]
      split_ifs
      · simpa using hρ.2.2.1.le
      · simp
    rw [map_one] at h1
    refine lt_of_le_of_ne h1 fun he => ?_
    rw [he] at hodd
    simp [v433296, w318744] at hodd
  have w922698 : w (A.z s.1) < 1 := by
    have e : A.z s.1 = (A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) +
        algebraMap (PadicAlgCl 2) F s.2 := by ring
    rw [e]
    exact Valuation.map_add_lt w hza (hs _ w350689)
  have hwz : w (A.z s.1) ≠ 0 := (Valuation.ne_zero_iff _).2 w333658
  have hcz : w (algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1) < 1 := by
    by_cases hc0 : A.c s.1 = 0
    · simp [hc0]
    by_cases ha0 : s.2 = 0
    · have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤ w (A.z s.1) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C ρ * Polynomial.X) := by
            simp [ha0, mul_div_cancel₀ _ ((map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1)]
          have w734129 : (Polynomial.C ρ * Polynomial.X).coeff 1 = ρ := by simp
          refine le_trans (le_trans (w494408 _ _ _ _ ((Polynomial.C ρ * Polynomial.X).coeff 1) ?_)
            (w347393 _ hρ _ ?_)) (le_of_eq (congrArg ((A.H s.1).v s.2 ρ) e.symm))
          · have h4 := hρ.2.2.2
            rw [ha0, norm_zero, max_eq_right (norm_nonneg _)] at h4
            rw [w734129]
            exact h4.le
          · rw [Polynomial.mem_support_iff, w734129]
            exact hρ.2.1
      have h2 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) < w (A.z s.1) := by
        refine lt_of_le_of_ne h1 fun he => w088828 ?_
        rw [ha0, map_zero, sub_zero, ← he, h0]
      rw [map_div₀]
      refine w638547 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      exact h2
    · have hIn : w231743 (A.c s.1) s.2 := hR.1.resolve_right ha0
      have hca : ‖A.c s.1‖ < ‖s.2‖ := hIn.2.resolve_left hc0
      have hq : ‖A.c s.1 / s.2‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 ha0)]
        exact hca
      have h1 : w (algebraMap (PadicAlgCl 2) F (A.c s.1)) ≤
          w (A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) :=
        hR.2.2 _ _ fun ρ hρ => by
          have e : A.z s.1 * algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2) = Polynomial.aeval
              ((A.z s.1 - algebraMap (PadicAlgCl 2) F s.2) / algebraMap (PadicAlgCl 2) F ρ)
              (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X + Polynomial.C (A.c s.1)) := by
            have h5 := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 hρ.2.1
            have w911673 := (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 ha0
            simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_div₀]
            field_simp
            ring
          have w734129 : (Polynomial.C (ρ * (A.c s.1 / s.2)) * Polynomial.X +
              Polynomial.C (A.c s.1)).coeff 0 = A.c s.1 := by simp
          rw [e]
          refine le_trans (w494408 _ _ _ _ _ (le_of_eq (congrArg norm w734129.symm)))
            (w347393 _ hρ _ ?_)
          rw [Polynomial.mem_support_iff, w734129]
          exact hc0
      rw [map_mul] at h1
      rw [map_div₀]
      refine w638547 (c := w (A.z s.1)) ?_
      rw [div_mul_cancel₀ _ hwz, one_mul]
      calc _ ≤ w (A.z s.1) * w (algebraMap (PadicAlgCl 2) F (A.c s.1 / s.2)) := h1
        _ < w (A.z s.1) * 1 := by
          rw [mul_comm, mul_comm _ (1 : Γ)]
          exact mul_lt_of_lt_one_left (zero_lt_iff.2 hwz) (hs _ hq) |>.trans_eq (one_mul _).symm
        _ = _ := mul_one _
  have hη : w η < 1 := by
    have h1 : w η ≤ 1 := by
      have h2 := hR.2.2 η 1 fun ρ hρ => by rw [map_one]; exact (w261015.small _ ρ hρ).le
      rwa [map_one] at h2
    obtain ⟨r, hr⟩ := hres η h1
    by_cases hr1 : ‖r‖ < 1
    · have e : η = (η - algebraMap (PadicAlgCl 2) F r) + algebraMap (PadicAlgCl 2) F r := by ring
      rw [e]
      exact Valuation.map_add_lt w hr (hs r hr1)
    exfalso
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr1
    have w573381 : ∀ ρ, w668408 (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ (η - algebraMap (PadicAlgCl 2) F r) =
        (A.H s.1).v s.2 ρ (algebraMap (PadicAlgCl 2) F r) := fun ρ hρ =>
      Valuation.map_sub_eq_of_lt_right _ (lt_of_lt_of_le (w261015.small _ ρ hρ)
        (by simpa using w494408 (A.H s.1).tov930451 s.2 ρ 1 r (by simpa using not_lt.1 hr1)))
    have w713276 : η - algebraMap (PadicAlgCl 2) F r ≠ 0 := by
      intro h
      have h2 := w573381 w873201 w401770
      rw [h, map_zero] at h2
      exact ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hr0)) h2.symm
    have h2 : w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) ≤ w (algebraMap (PadicAlgCl 2) F r⁻¹) :=
      hR.2.2 _ _ fun ρ hρ => by
        simp only [map_inv₀]
        rw [w573381 ρ hρ]
    have h3 : w (algebraMap (PadicAlgCl 2) F r⁻¹) ≤ 1 :=
      w399561 _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 hr1))
    have h4 : (1 : Γ) ≤ w (η - algebraMap (PadicAlgCl 2) F r) := by
      calc (1 : Γ) = w ((η - algebraMap (PadicAlgCl 2) F r)⁻¹) *
            w (η - algebraMap (PadicAlgCl 2) F r) := by
            rw [← map_mul, inv_mul_cancel₀ w713276, map_one]
        _ ≤ 1 * w (η - algebraMap (PadicAlgCl 2) F r) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) zero_le
        _ = _ := one_mul _
    exact (not_lt.2 h4) hr
  have hx3 : ∀ k, w (![A.z s.1, algebraMap (PadicAlgCl 2) F (A.c s.1) / A.z s.1, η] k) < 1 := by
    intro k
    fin_cases k
    · exact w922698
    · exact hcz
    · exact hη
  obtain ⟨hu1, hu0⟩ := w252842 w w399561 w313712 hx3 hA1 hB1 w127249
  obtain ⟨w257856, -⟩ := w252842 w w399561 w313712 hx3 hA2 w347809 w488405
  rw [← he1] at hu1 hu0
  rw [← w441559] at w257856
  have w255963 := hPz P hP0
  have w117895 := hPz Q w307765
  have hw1 : w (g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P) = 1 := by
    refine le_antisymm hu1 (not_lt.1 fun h => ?_)
    have h2 := mul_lt_one_of_lt_of_le h w257856
    have e1 : g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        (Polynomial.aeval (A.z s.1) P / (g * Polynomial.aeval (A.z s.1) Q)) = 1 := by
      field_simp
    rw [← map_mul, e1, map_one] at h2
    exact lt_irrefl _ h2
  have e : g * Polynomial.aeval (A.z s.1) Q =
      g * Polynomial.aeval (A.z s.1) Q / Polynomial.aeval (A.z s.1) P *
        Polynomial.aeval (A.z s.1) P := by
    rw [div_mul_cancel₀ _ w255963]
  obtain ⟨i, hi, hci⟩ := w082170 w h0 hle w088828 hP0 w307765 e hu0 hw1 hwc hc
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), hci, ?_⟩
  have e2 : ∀ c' : PadicAlgCl 2, g - algebraMap (PadicAlgCl 2) F c' =
      (g - algebraMap (PadicAlgCl 2) F c) + algebraMap (PadicAlgCl 2) F (c - c') := by
    intro c'
    rw [map_sub]
    ring
  rw [e2]
  exact Valuation.map_add_lt w hc (hs _ hci)

theorem w450929 (r : ℝ) (s : ℤ) :
    w553964 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold w553964
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem w491210 (r : ℝ) (s : ℤ) :
    w875373 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold w875373
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem w093461 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem w511633 :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem w104444 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    w553964 (γ * δ) = w553964 γ + w553964 δ ∧ w875373 (γ * δ) = w875373 γ + w875373 δ ∧ w553964 γ⁻¹ = -w553964 γ ∧ w875373 γ⁻¹ = -w875373 γ ∧
    (γ ≤ δ ↔ w553964 γ < w553964 δ ∨ (w553964 γ = w553964 δ ∧ w875373 δ ≤ w875373 γ)) ∧
    (w553964 γ = w553964 δ → w875373 γ = w875373 δ → γ = δ) ∧ w553964 1 = 0 ∧ w875373 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := w093461 γ hγ
  obtain ⟨b, n, rfl⟩ := w093461 δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, w450929, w450929, w450929]
  · rw [hmul, w491210, w491210, w491210]
    ring
  · rw [hinv, w450929, w450929]
  · rw [hinv, w491210, w491210]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, w450929,
      w450929, w491210, w491210]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [w450929, w450929, w491210, w491210]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [w511633, w450929]
  · rw [w511633, w491210]
    simp

theorem w285885 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.w579066 x ≤ S.w579066 y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.w579066 x ≠ 0 := (S.w579066).ne_zero_iff.2 hx
    have hy0 : S.w579066 y ≠ 0 := (S.w579066).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have w590547 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := w104444 _ _ hxd w590547
    obtain ⟨-, -, -, -, w635673, w979414, -, -⟩ := w104444 _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact w635673.2 (Or.inl h)
    · exact (w979414 h ((S.w342915 x).trans (S.w342915 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.w579066 (p : F) ≠ 0 := (S.w579066).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, w802905⟩ := w104444 1 (S.w579066 (p : F)) one_ne_zero h0
    have hlg : w553964 (S.w579066 (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, w802905, S.w342915]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, w860464, -⟩ := w104444 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', w860464, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem w855153 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.w579066 x = S.w579066 y :=
  le_antisymm ((w285885 S d).1 x y h.le) ((w285885 S d).1 y x h.ge)

theorem w844444 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : v895175 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : v930451 D z c) (A B C : F → F)
    (w110546 : ∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g)
    (w469865 : ∀ ρ, w668408 c a ρ → w559789.w710782 (z - algebraMap _ F a) A B C (H.v a ρ))
    (hodd : Odd (w875373 (S.w d (z - algebraMap _ F a))))
    (w815496 : ∀ g h, (∀ ρ, w668408 c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    w559789.w476491 S.w579066 (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (w285885 S d).1
  have w389500 : w875373 (0 : Γ) = 0 := by simp [w875373]
  have w846707 : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, w389500] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 w846707
  refine ⟨w846707, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have w713276 : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg w875373 heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (w104444 _ _ hwx hwx).2.1, (w104444 _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (w104444 _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) w713276
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact w855153 S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact w855153 S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := w110546 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact w815496 _ _ fun ρ hρ => ((w469865 ρ hρ) g).2.2

theorem w688125 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : v930451 D z c)
    (w : Valuation F Γ) (w815496 : ∀ g h, (∀ ρ, w668408 c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply w815496
  intro ρ hρ
  have w401770 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.w290733 a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have w573381 : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have w713276 : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact w401770
    rw [div_eq_one_iff_eq w713276] at hg
    exact hg
  have hl := H.w994276 a ρ hρ g
  rw [map_mul, map_mul, w573381]
  rw [map_mul] at hl
  exact hl

theorem w985270 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w559789.w198150 S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.w579066 (D (τ d)) * S.w579066 t = S.w579066 (τ d) * S.w579066 (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (w285885 S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.w579066 (τ d)), mul_comm (S.w579066 (D (τ d)))]
  exact h2

theorem w848868 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w559789.w198150 S t) (w378312 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      w875373 (S.w d g) + w875373 (S.w d (D (τ d))) ≤ w875373 (S.w d (D g)) + w875373 (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact w378312 (map_zero D)
  have w105040 : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 w378312))
      heq.symm
  refine ⟨w105040, ?_⟩
  obtain ⟨w551961, w110744⟩ := hτ d
  have hrel := w985270 S t hB τ hlip d
  have hw0 : S.w579066 (D g * τ d) = S.w579066 (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.w579066 t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.w579066 (D g) * S.w579066 (τ d) * S.w579066 t = (S.w579066 (D g) * S.w579066 t) * S.w579066 (τ d) := by ac_rfl
      _ = S.w579066 g * (S.w579066 (τ d) * S.w579066 (D t)) := by rw [heq]; ac_rfl
      _ = S.w579066 g * S.w579066 (D (τ d)) * S.w579066 t := by rw [← hrel]; ac_rfl
  have hlg : w553964 (S.w d (D g * τ d)) = w553964 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero w105040 w551961)
  have w570428 : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg w110744)
  rcases ((w104444 _ _ n1 w570428).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (w104444 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 w110744)).2.1,
      (w104444 _ _ ((Valuation.ne_zero_iff _).2 w105040) ((Valuation.ne_zero_iff _).2 w551961)).2.1]
      at h
    linarith

theorem w559406 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w559789.w198150 S t) (w378312 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, w875373 (S.w d (τ d)) - w875373 (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t)) (d : S.Dir)
    (hz : w875373 (S.w d g) = 0) : 0 ≤ w875373 (S.w d (D g)) := by
  have w105040 := (w848868 S t hB w378312 τ hτ hlip g hg heq d).1
  have w371075 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact w371075 hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := w104444 (1 : Γ) 1 one_ne_zero one_ne_zero
  have w216540 : w553964 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have w068834 : w875373 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have w678409 : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have w973017 : S.w579066 (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have w264712 : w875373 (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have w701715 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have w655779 : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have w713276 : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (w104444 _ _ w713276 one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, w973017, w216540]
    · rw [map_mul, (w104444 _ _ w701715 ((Valuation.ne_zero_iff _).2 hg)).2.1, w264712, hz,
        w068834, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq w655779)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have w706330 : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, w678409]
  have w767044 : h ≠ 0 := by
    intro h0
    have := w706330
    rw [h0, map_zero] at this
    exact mul_ne_zero hci w105040 this.symm
  have w424826 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 w767044
  have w103909 : w553964 (S.w d h) ≤ 0 := by
    rcases ((w104444 _ _ w424826 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have w095200 : S.w579066 h ≤ 1 := by
    refine ((w104444 _ _ ((Valuation.ne_zero_iff _).2 w767044) one_ne_zero).2.2.2.2.1).2 ?_
    rw [w216540, w068834, S.w342915, ← S.size d]
    rcases lt_or_eq_of_le w103909 with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have w478220 : S.w579066 (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 w378312
  have w555426 : S.w579066 (D h * t) = S.w579066 (D t) := by
    rw [w706330, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, w973017, one_mul]
  have w700477 : S.w579066 (D h * t) ≤ S.w579066 h * S.w579066 (D t) := hB.2 h
  have w320434 : S.w579066 h * S.w579066 (D t) ≤ S.w579066 (D t) := mul_le_of_le_one_left' w095200
  have w164859 : S.w579066 (D h * t) = S.w579066 h * S.w579066 (D t) :=
    le_antisymm w700477 (by rw [w555426]; exact w320434)
  have w012041 : S.w579066 h = 1 := by
    apply mul_right_cancel₀ w478220
    rw [one_mul, ← w164859, w555426]
  have w999978 : 1 ≤ w875373 (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((w104444 _ _ one_ne_zero w424826).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [w216540, S.size, w012041, w216540]
    · rw [w068834]; omega
  obtain ⟨-, hk⟩ := w848868 S t hB w378312 τ hτ hlip h w767044 w164859 d
  have w340921 : w875373 (S.w d (D h)) = w875373 (S.w d (D g)) := by
    rw [w706330, map_mul, (w104444 _ _ w701715 ((Valuation.ne_zero_iff _).2 w105040)).2.1, w264712,
      zero_add]
  have := h1 d
  linarith

theorem w890891 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (t : F) (hB : w559789.w198150 S t) (w378312 : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, w875373 (S.w d (τ d)) - w875373 (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, w875373 (S.w d (τ d)) - w875373 (S.w d (D (τ d))) ≤ 0) : w559789.w505239 S X := by
  refine ⟨t, hB, w378312, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := w848868 S t hB w378312 τ hτ hlip g hg heq d
  have ha : w875373 (S.w d g) - 1 ≤ w875373 (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun w537520 => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le w537520 with hpos | w579418
    · linarith
    · exact w559406 S t hB w378312 τ hτ hlip h1 g hg heq d w579418.symm
  · have := h0 d hX
    linarith

theorem w182971 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
    (hA : A.w514595) (hfl : v078632 D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)


theorem w485516 (hS : w559789.w514921) {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} (A : v420879 l D)
    (hA : A.w514595) (hF : v078632 D) {base : Set F} {T : A.I × PadicAlgCl 2 → Set F}
    (N : v394223 A base T) (x : N.V) : w559789.w505239 (N.S x) ∅ := by
  set d0 := N.up x with w579870
  have w815496 : ∀ d, A.v977017 (N.src ⟨x, d⟩) ((N.S x).w d) := fun d => (N.w617739 ⟨x, d⟩).1
  have hDz : ∀ d : (N.S x).Dir,
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro d
    simp
  have w713276 : ∀ d : (N.S x).Dir,
      A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro d h
    have := (w815496 d).2.1
    rw [h, map_zero] at this
    simp [w875373] at this
  obtain ⟨η, Φ, he, w604799, hpr⟩ := hA (N.src ⟨x, d0⟩).1
  obtain ⟨A', B', C', h1, h2, -⟩ := hS 2 F D rfl (A.z (N.src ⟨x, d0⟩).1) (A.c (N.src ⟨x, d0⟩).1)
    η Φ (A.H (N.src ⟨x, d0⟩).1).tov930451 he w604799 hpr (N.src ⟨x, d0⟩).2 (w815496 d0).1
  refine w890891 (N.S x)
    (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
    (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ ∅ ?_
    (fun d hd => absurd hd (Set.notMem_empty d))
  · exact w844444 (N.S x) d0 (A.H _).tov930451 A' B' C' h1 h2 (w815496 d0).2.1 (w815496 d0).2.2
  · intro g
    rw [← map_mul]
    exact (w285885 (N.S x) d0).1 _ _
      (w688125 (A.H _).tov930451 _ (w815496 d0).2.2 g)
  · rw [hDz]
    exact w182971 A hA hF _
  · intro d
    refine ⟨w713276 d, ?_⟩
    rw [hDz]
    exact w182971 A hA hF _
  · intro d g
    exact w688125 (A.H _).tov930451 _ (w815496 d).2.2 g
  · intro d
    rw [hDz]
    exact (N.w617739 ⟨x, d⟩).2.2

theorem w607866 {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) {k : ℕ} (hk : P.natDegree ≤ k) : Polynomial.aeval t P ∈ w176095 K t k := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_induction _ (· ∈ w176095 K t k) (fun a b ha hb => by simpa using w176095.add ha hb)
    (w176095.mono (by simpa using w176095.c (K := K) (t := t) (0 : K)) (Nat.zero_le k)) fun i hi => ?_
  rw [Algebra.smul_def]
  have hi' : i ≤ k := by have := Finset.mem_range.1 hi; omega
  have h1 : algebraMap K F (P.coeff i) ∈ w176095 K t 0 := w176095.c (P.coeff i)
  have h2 : t ^ i ∈ w176095 K t (1 * i) := w176095.pow w176095.v594492 i
  have h3 := w176095.mul h1 h2
  rw [zero_add, one_mul] at h3
  exact w176095.mono h3 hi'

theorem w889401 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t g : F}
    (n : ℕ) (a : ℕ → Polynomial K) {k : ℕ} (hk : ∀ i < n, (a i).natDegree ≤ k)
    (hg : g ^ n + ∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i = 0) :
    g ∈ w176095 K t k := by
  intro u hu
  by_contra hlt
  rw [not_le] at hlt
  have hM : (1 : Γ) ≤ max 1 (u t) ^ k := one_le_pow₀ (le_max_left _ _)
  have hg1 : 1 < u g := lt_of_le_of_lt hM hlt
  have hsum : u (∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i) < u (g ^ n) := by
    refine Valuation.map_sum_lt u
      (by rw [map_pow]; exact pow_ne_zero _ (lt_trans zero_lt_one hg1).ne') fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [map_mul, map_pow, map_pow]
    have h1 := w607866 (K := K) t (a i) (hk i hi') u hu
    calc u (Polynomial.aeval t (a i)) * u g ^ i < u g * u g ^ i :=
          mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 hlt)
            (pow_pos (lt_trans zero_lt_one hg1) i)
      _ = u g ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ u g ^ n := pow_le_pow_right₀ hg1.le hi'
  have he : g ^ n = -∑ i ∈ Finset.range n, Polynomial.aeval t (a i) * g ^ i :=
    eq_neg_of_add_eq_zero_left hg
  rw [he, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem w072542 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  rw [w968866 γ hγ, w968866 δ hδ, v935861, w318744, w318744, w318744]

theorem w903573 (γ : Γ) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp [w875373]; rfl
    · simp [w875373]
  · induction n with
    | zero => simp [w875373]; rfl
    | succ n ih =>
      rw [pow_succ, w072542 (pow_ne_zero _ h) h, ih]
      push_cast; ring

theorem w434544 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (c : K) : w875373 (w (algebraMap K F c)) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c
    (show 0 < (w875373 (w (algebraMap K F c))).natAbs + 1 by omega)
  have e := w903573 (w (algebraMap K F d)) ((w875373 (w (algebraMap K F c))).natAbs + 1)
  rw [← map_pow, ← map_pow, hd] at e
  set m := w875373 (w (algebraMap K F c))
  set m' := w875373 (w (algebraMap K F d))
  push_cast at e
  rcases eq_or_ne m' 0 with h0 | h0
  · simpa [h0] using e
  · exfalso
    have a := congrArg abs e
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < |m| + 1)] at a
    have : 1 ≤ |m'| := Int.one_le_abs h0
    nlinarith [abs_nonneg m]

namespace w443752

theorem w835700 {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (ht : Transcendental K t) : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀ := by
  classical
  by_contra h
  have h1 : Transcendental (Algebra.adjoin K ({t} : Set F)) t₀ := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.transcendental_adjoin_iff.mp h
  have hx : AlgebraicIndependent K (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h2 : AlgebraicIndependent K (fun o : Option Unit => o.elim t₀ (fun _ => t)) := by
    refine AlgebraicIndependent.option_iff.mpr ⟨hx, ?_⟩
    have e : Set.range (fun _ : Unit => t) = {t} := Set.range_const
    rw [e]
    exact h1
  have h3 := h2.cardinalMk_le_trdeg
  have ha : Algebra.IsAlgebraic (IntermediateField.adjoin K ({t₀} : Set F)) F := inferInstance
  have hb : Algebra.IsAlgebraic (Algebra.adjoin K ({t₀} : Set F)) F := by
    open IntermediateField.algebraAdjoinAdjoin in
    exact IntermediateField.isAlgebraic_adjoin_iff_top.mp ha
  have h4 := Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({t₀} : Set F)
  have h5 := h3.trans h4
  simp at h5

theorem w593856 {K F : Type} [Field K] [Field F] [Algebra K F] {t t₀ : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K ({t₀} : Set F)) F)
    (halg : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) t₀) :
    FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F := by
  set E := IntermediateField.adjoin K ({t} : Set F)
  set w465394 := IntermediateField.adjoin K ({t₀} : Set F)
  set M : IntermediateField E F := IntermediateField.adjoin E ({t₀} : Set F)
  have hM : FiniteDimensional E M := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have hle : w465394 ≤ M.restrictScalars K := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self E t₀
  let _ : SMul w465394 M := ⟨fun r m => ⟨(r : F) * m, M.mul_mem (hle r.2) m.2⟩⟩
  have : IsScalarTower w465394 M F := ⟨fun r m x => by
    show ((r : F) * m) * x = r * (m * x)
    exact mul_assoc _ _ _⟩
  have : FiniteDimensional M F := Module.Finite.of_restrictScalars_finite w465394 M F
  exact Module.Finite.trans M F

theorem w941102 {K F : Type} [NormedField K] [Field F] [Algebra K F] (t : F)
    (P : Polynomial K) :
    ∃ c : K, ∀ w ∈ v878938 K t, w (Polynomial.aeval t P) = w (algebraMap K F c) := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨0, fun w _ => by simp⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image P.support (fun m => ‖P.coeff m‖)
    (Polynomial.support_nonempty.2 hP)
  refine ⟨P.coeff n, fun w hw => ?_⟩
  rw [hw.2 P]
  exact le_antisymm (Finset.sup_le fun m hm => (hw.1 _ _).2 (hmax m hm))
    (Finset.le_sup (f := fun m => w (algebraMap K F (P.coeff m))) hn)

theorem w493090 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ v878938 K t) (hw' : w' ∈ v878938 K t) (P R : Polynomial K) :
    w (Polynomial.aeval t P) ≤ w (Polynomial.aeval t R) ↔
      w' (Polynomial.aeval t P) ≤ w' (Polynomial.aeval t R) := by
  obtain ⟨c, hc⟩ := w941102 t P
  obtain ⟨d, hd⟩ := w941102 t R
  rw [hc w hw, hd w hw, hc w' hw', hd w' hw', hw.1, hw'.1]

theorem w329067 {F : Type} [Field F] (v : Valuation F Γ) {a b c d : F}
    (hb : b ≠ 0) (hd : d ≠ 0) : v (a / b) ≤ v (c / d) ↔ v (a * d) ≤ v (c * b) := by
  have hpos : 0 < v (b * d) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff v).2 (mul_ne_zero hb hd)
  rw [← mul_le_mul_iff_of_pos_right hpos, ← map_mul, ← map_mul]
  have e1 : a / b * (b * d) = a * d := by field_simp
  have e2 : c / d * (b * d) = c * b := by field_simp
  rw [e1, e2]

theorem w846728 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F}
    {w w' : Valuation F Γ} (hw : w ∈ v878938 K t) (hw' : w' ∈ v878938 K t) {x y : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F))
    (hy : y ∈ IntermediateField.adjoin K ({t} : Set F)) :
    w x ≤ w y ↔ w' x ≤ w' y := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  obtain ⟨R, S, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K y).1 hy
  rcases eq_or_ne (Polynomial.aeval t Q) 0 with hQ | hQ
  · simp [hQ]
  rcases eq_or_ne (Polynomial.aeval t S) 0 with hS | hS
  · simp only [hS, div_zero, map_zero, le_zero_iff, Valuation.zero_iff]
  rw [w329067 w hQ hS, w329067 w' hQ hS, ← map_mul, ← map_mul]
  exact w493090 hw hw' _ _

theorem w525864 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ v878938 K t) (P : Polynomial K) :
    w875373 (w (Polynomial.aeval t P)) = 0 := by
  rw [hw.2 P]
  refine Finset.sup_induction (p := fun γ : Γ => w875373 γ = 0) ?_ ?_ ?_
  · show w875373 (⊥ : Γ) = 0
    have h : (⊥ : Γ) = 0 := rfl
    rw [h]; simp [w875373]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_of_le_right h]; exact hb
    · rw [sup_of_le_left h]; exact ha
  · intro n _
    exact w434544 w (P.coeff n)

theorem w958444 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    w875373 (γ / δ) = w875373 γ - w875373 δ := by
  have h1 : w875373 (δ * δ⁻¹) = 0 := by rw [mul_inv_cancel₀ hδ, v433296, w318744]
  rw [w072542 hδ (inv_ne_zero hδ)] at h1
  rw [div_eq_mul_inv, w072542 hγ (inv_ne_zero hδ)]
  omega

theorem w771874 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F]
    [Algebra K F] {t : F} {w : Valuation F Γ} (hw : w ∈ v878938 K t) {x : F}
    (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) : w875373 (w x) = 0 := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  rcases eq_or_ne (Polynomial.aeval t r) 0 with hr | hr
  · rw [hr, zero_div, map_zero]; simp [w875373]
  rcases eq_or_ne (Polynomial.aeval t s) 0 with hs | hs
  · rw [hs, div_zero, map_zero]; simp [w875373]
  rw [map_div₀, w958444 ((w.ne_zero_iff).2 hr) ((w.ne_zero_iff).2 hs),
    w525864 hw, w525864 hw, sub_zero]

theorem w490119 {K F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F]
    {t : F} (hfin : FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F)
    {w : Valuation F Γ} (hw : w ∈ v878938 K t) (g : F) : w875373 (w g) = 0 := by
  classical
  set E := IntermediateField.adjoin K ({t} : Set F)
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; simp [w875373]
  by_contra hm
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set p := minpoly E g
  have w295639 : p.Monic := minpoly.monic hint
  have hp : Polynomial.aeval g p = 0 := minpoly.aeval E g
  set n := p.natDegree
  set T : ℕ → F := fun i => ((p.coeff i : E) : F) * g ^ i
  have hsum : ∑ i ∈ Finset.range (n + 1), T i = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]; rfl
  have w316762 : w g ≠ 0 := (w.ne_zero_iff).2 hg
  have w088828 : ∀ i, T i ≠ 0 → w875373 (w (T i)) = i * w875373 (w g) := by
    intro i hi
    have hc : ((p.coeff i : E) : F) ≠ 0 := fun h => hi (by simp only [T, h, zero_mul])
    simp only [T]
    rw [map_mul, map_pow, w072542 ((w.ne_zero_iff).2 hc) (pow_ne_zero _ w316762),
      w903573, w771874 hw (p.coeff i).2, zero_add]
  have w536135 : T n ≠ 0 := by
    simp only [T]
    rw [show ((p.coeff n : E) : F) = 1 by
      rw [show p.coeff n = 1 from w295639.coeff_natDegree]; rfl, one_mul]
    exact pow_ne_zero _ hg
  obtain ⟨i0, w802658, hmax⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun i => w (T i))
    ⟨n, Finset.self_mem_range_succ n⟩
  have hpos : w (T i0) ≠ 0 := by
    intro h0
    have := hmax n (Finset.self_mem_range_succ n)
    rw [h0] at this
    exact (w.ne_zero_iff).2 w536135 (le_antisymm this zero_le')
  have w404670 : T i0 ≠ 0 := (w.ne_zero_iff).1 hpos
  have hlt : ∀ i ∈ (Finset.range (n + 1)).erase i0, w (T i) < w (T i0) := by
    intro i hi
    obtain ⟨w713276, hi'⟩ := Finset.mem_erase.1 hi
    refine lt_of_le_of_ne (hmax i hi') fun heq => ?_
    by_cases hTi : T i = 0
    · exact hpos (by rw [← heq, hTi, map_zero])
    · have h1 := w088828 i hTi
      rw [heq, w088828 i0 w404670] at h1
      have h2 : ((i0 : ℤ) - i) * w875373 (w g) = 0 := by rw [sub_mul]; omega
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact w713276 (by omega)
      · exact hm h3
  have w220781 := Valuation.map_sum_lt w hpos hlt
  have hw0 := congrArg w hsum
  rw [← Finset.add_sum_erase _ _ w802658, Valuation.map_add_eq_of_lt_left w w220781, map_zero] at hw0
  exact hpos hw0

theorem w725401 {F : Type} [Field F] {w : Valuation F Γ} (h : ∀ g, w875373 (w g) = 0)
    {g : F} (hg : g ≠ 0) : w g = mk (w553964 (w g)) 0 := by
  conv_lhs => rw [w968866 (w g) ((Valuation.ne_zero_iff w).mpr hg), h g]

theorem w995582 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, w875373 (w g) = 0) {g : F} (hg : g ≠ 0) : w g < 1 ↔ w553964 (w g) < 0 := by
  have e := w725401 h hg
  generalize w553964 (w g) = a at e ⊢
  rw [e, v433296, ← not_le, v568652]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact h1
    · exact absurd (Or.inr ⟨h1.symm, le_rfl⟩) hh
    · exact absurd (Or.inl h1) hh
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem w260984 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, w875373 (w g) = 0) {g : F} (hg : g ≠ 0) : 1 < w g ↔ 0 < w553964 (w g) := by
  have e := w725401 h hg
  generalize w553964 (w g) = a at e ⊢
  rw [e, v433296, ← not_le, v568652]
  constructor
  · intro hh
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · exact absurd (Or.inl h1) hh
    · exact absurd (Or.inr ⟨h1, le_rfl⟩) hh
    · exact h1
  · rintro hh (h1 | ⟨h1, -⟩) <;> linarith

theorem w439746 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, w875373 (w g) = 0) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w553964 (w (g * k)) = w553964 (w g) + w553964 (w k) := by
  have eg := w725401 h hg
  have w568829 := w725401 h hk
  generalize w553964 (w g) = a at eg ⊢
  generalize w553964 (w k) = b at w568829 ⊢
  rw [map_mul, eg, w568829, v935861, w857264]

theorem w305375 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, w875373 (w g) = 0) {g : F} (hg : g ≠ 0) : w553964 (w g⁻¹) = -w553964 (w g) := by
  have e := w439746 h hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg, map_one, v433296, w857264] at e
  linarith

theorem w127566 {F : Type} [Field F] {w : Valuation F Γ}
    (h : ∀ g, w875373 (w g) = 0) {b x : F} (hb : b ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    w553964 (w (b * x ^ n)) = w553964 (w b) + n * w553964 (w x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, w439746 h (mul_ne_zero hb (pow_ne_zero _ hx)) hx,
      ih]
    push_cast; ring

theorem w589378 {F : Type} [Field F] {w₁ w₂ : Valuation F Γ}
    (h₁ : ∀ g, w875373 (w₁ g) = 0) (h₂ : ∀ g, w875373 (w₂ g) = 0)
    (n₁ : ∃ g, g ≠ 0 ∧ w₁ g < 1) (n₂ : ∃ g, g ≠ 0 ∧ w₂ g < 1)
    (w713276 : ¬ w₁.IsEquiv w₂) : ∃ c, w₁ c < 1 ∧ 1 < w₂ c := by
  have key : ∃ x, (w₁ x ≤ 1 ∧ 1 < w₂ x) ∨ (1 < w₁ x ∧ w₂ x ≤ 1) := by
    by_contra hc
    push_neg at hc
    apply w713276
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    rcases hc x with ⟨h1, h2⟩
    constructor
    · intro hx
      by_contra hx'
      exact (not_le.mp hx') |> fun hx'' => absurd (h1 hx) (not_le.mpr hx'')
    · intro hx
      by_contra hx'
      exact absurd hx (not_le.mpr (h2 (not_le.mp hx')))
  obtain ⟨x, hx⟩ := key
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx2
    obtain ⟨b, w277002, hb⟩ := n₁
    have s2 := (w260984 h₂ x0).mp hx2
    have s1 := w042134 hx1
    have t1 := (w995582 h₁ w277002).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-w553964 (w₂ b) / w553964 (w₂ x))
    have c0 : b * x ^ n ≠ 0 := mul_ne_zero w277002 (pow_ne_zero _ x0)
    refine ⟨b * x ^ n, ?_, ?_⟩
    · rw [w995582 h₁ c0, w127566 h₁ w277002 x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith
    · rw [w260984 h₂ c0, w127566 h₂ w277002 x0]
      rw [div_lt_iff₀ s2] at hn
      linarith
  · have x0 : x ≠ 0 := by
      rintro rfl
      simp at hx1
    obtain ⟨b, w277002, hb⟩ := n₂
    have s1 := (w260984 h₁ x0).mp hx1
    have s2 := w042134 hx2
    have t2 := (w995582 h₂ w277002).mp hb
    obtain ⟨n, hn⟩ := exists_nat_gt (-w553964 (w₁ b) / w553964 (w₁ x))
    have bi : b⁻¹ ≠ 0 := inv_ne_zero w277002
    have w596062 : x⁻¹ ≠ 0 := inv_ne_zero x0
    have c0 : b⁻¹ * x⁻¹ ^ n ≠ 0 := mul_ne_zero bi (pow_ne_zero _ w596062)
    refine ⟨b⁻¹ * x⁻¹ ^ n, ?_, ?_⟩
    · rw [w995582 h₁ c0, w127566 h₁ bi w596062,
        w305375 h₁ w277002, w305375 h₁ x0]
      rw [div_lt_iff₀ s1] at hn
      rw [mul_neg]
      linarith
    · rw [w260984 h₂ c0, w127566 h₂ bi w596062,
        w305375 h₂ w277002, w305375 h₂ x0]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith

theorem w602948 {a b : Γ} (ha : a < 1) (w459547 : w875373 a = 0) (w994911 : w875373 b = 0) :
    ∀ᶠ n : ℕ in Filter.atTop, a ^ n * b < 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact Filter.Eventually.of_forall fun n => by simp
  rcases eq_or_ne a 0 with rfl | ha0
  · exact Filter.eventually_atTop.2 ⟨1, fun n hn => by simp [zero_pow (by omega : n ≠ 0)]⟩
  obtain ⟨α, rfl⟩ : ∃ α, a = mk α 0 := ⟨w553964 a, w459547 ▸ w968866 a ha0⟩
  obtain ⟨β, rfl⟩ : ∃ β, b = mk β 0 := ⟨w553964 b, w994911 ▸ w968866 b hb⟩
  have hα : α < 0 := by
    by_contra h
    replace h := not_lt.1 h
    refine ha.not_ge ?_
    rw [v433296, v568652]
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, le_rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (β / -α)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have w462571 : mk α 0 ^ n = mk (n * α) 0 := by
    rw [← zpow_natCast, w741759]
    simp
  have hβ : β < n * -α := by
    have h1 := (div_lt_iff₀ (neg_pos.2 hα)).1 hN
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [w462571, v935861, add_zero]
  refine lt_of_not_ge fun h => ?_
  rw [v433296, v568652] at h
  rcases h with h | ⟨h, -⟩ <;> linarith

theorem w837218 {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, w875373 (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (w713276 : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) (S : Finset (Fin m))
    (hS : i ∉ S) : ∃ z, 1 < ws i z ∧ ∀ j ∈ S, ws j z < 1 := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg0, hg⟩ := hn i
    refine ⟨g⁻¹, ?_, by simp⟩
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((ws i).ne_zero_iff.2 hg0))).2 hg
  | insert k S hk ih =>
    obtain ⟨z, hzi, w055033⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    have hki : k ≠ i := fun h => hS (h ▸ Finset.mem_insert_self k S)
    obtain ⟨y, hyk, hyi⟩ := w589378 (hr k) (hr i) (hn k) (hn i) (w713276 k i hki)
    have w000881 : ∀ᶠ n : ℕ in Filter.atTop, ∀ j ∈ S, ws j z ^ n * ws j y < 1 :=
      (Filter.eventually_all_finset S).2 fun j hj =>
        w602948 (w055033 j hj) (hr j z) (hr j y)
    obtain ⟨n, hnS, hn1⟩ := (w000881.and (Filter.eventually_ge_atTop 1)).exists
    have w167897 : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
    rcases lt_trichotomy (ws k z) 1 with h | h | h
    · refine ⟨z, hzi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      exacts [h, w055033 j hj]
    · refine ⟨z ^ n * y, ?_, fun j hj => ?_⟩
      · rw [map_mul, map_pow]
        exact lt_of_lt_of_le hyi (le_mul_of_one_le_left' (one_le_pow₀ hzi.le))
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, map_pow, h, one_pow, one_mul]
          exact hyk
        · rw [map_mul, map_pow]
          exact hnS j hj
    · have w619423 : ∀ l, 1 < ws l z → ws l (z ^ n * y / (1 + z ^ n)) = ws l y := by
        intro l hl
        have w308160 : ws l z ^ n ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hl).ne'
        have w239942 : ws l 1 < ws l (z ^ n) := by
          rw [map_one, map_pow]
          exact one_lt_pow₀ hl (by omega)
        have e : ws l (1 + z ^ n) = ws l z ^ n := by
          rw [(ws l).map_add_eq_of_lt_right w239942, map_pow]
        rw [map_div₀, map_mul, map_pow, e, mul_comm, mul_div_assoc, div_self w308160, mul_one]
      refine ⟨z ^ n * y / (1 + z ^ n), by rw [w619423 i hzi]; exact hyi, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [w619423 j h]
        exact hyk
      · have hj1 : ws j (z ^ n) < ws j 1 := by
          rw [map_one, map_pow]
          exact pow_lt_one₀ zero_le (w055033 j hj) (by omega)
        have e : ws j (1 + z ^ n) = 1 := by
          rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
        rw [map_div₀, e, div_one, map_mul, map_pow]
        exact hnS j hj

theorem w191461 {F : Type} [Field F] {m : ℕ} (ws : Fin m → Valuation F Γ)
    (hr : ∀ i g, w875373 (ws i g) = 0) (hn : ∀ i, ∃ g, g ≠ 0 ∧ ws i g < 1)
    (w713276 : ∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) (i : Fin m) :
    ∃ f, ws i (f - 1) < 1 ∧ ∀ j, j ≠ i → ws j f < 1 := by
  obtain ⟨z, hzi, w055033⟩ := w837218 ws hr hn w713276 i (Finset.univ.erase i) (by simp)
  have w333658 : ws i z ≠ 0 := (zero_lt_one.trans hzi).ne'
  have hi1 : ws i 1 < ws i z := by rw [map_one]; exact hzi
  have h1 : ws i (1 + z) = ws i z := (ws i).map_add_eq_of_lt_right hi1
  have w754179 : (1 + z) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact w333658 h1.symm
  refine ⟨z / (1 + z), ?_, fun j hj => ?_⟩
  · have e : z / (1 + z) - 1 = -(1 + z)⁻¹ := by
      field_simp
      ring
    rw [e, Valuation.map_neg, map_inv₀, h1]
    exact (inv_lt_one₀ (zero_lt_iff.2 w333658)).2 hzi
  · have hj' := w055033 j (by simp [hj])
    have hj1 : ws j z < ws j 1 := by rw [map_one]; exact hj'
    have e : ws j (1 + z) = 1 := by rw [(ws j).map_add_eq_of_lt_left hj1, map_one]
    rw [map_div₀, e, div_one]
    exact hj'

theorem w454795 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} {m : ℕ}
    (ws : Fin m → Valuation F Γ) (hw : ∀ i, ws i ∈ v878938 K t) (f : Fin m → F)
    (h1 : ∀ i, ws i (f i - 1) < 1) (h2 : ∀ i j, j ≠ i → ws j (f i) < 1) :
    LinearIndependent (IntermediateField.adjoin K ({t} : Set F)) f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a hsum
  by_contra w713276
  push Not at w713276
  obtain ⟨k, hk⟩ := w713276
  have w107972 : ∀ i j, ws j (a i • f i) = ws j (a i : F) * ws j (f i) := fun i j => by
    rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply]
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ws k (a i : F))
    ⟨k, Finset.mem_univ _⟩
  have hle : ∀ i, ws i0 (a i : F) ≤ ws i0 (a i0 : F) := fun i =>
    (w846728 (hw k) (hw i0) (a i).2 (a i0).2).1 (hmax i (Finset.mem_univ _))
  have w532320 : (a k : F) ≠ 0 := fun h => hk (Subtype.ext h)
  have hpos : ws i0 (a i0 : F) ≠ 0 := by
    intro h0
    have h' : ws i0 (a k : F) = 0 := le_antisymm (h0 ▸ hle k) zero_le
    exact w532320 ((Valuation.zero_iff _).1 h')
  have hf1 : ws i0 (f i0) = 1 := by
    have := Valuation.map_eq_of_sub_lt (ws i0) (x := 1) (y := f i0) (by rw [map_one]; exact h1 i0)
    simpa using this
  have hT : ws i0 (a i0 • f i0) = ws i0 (a i0 : F) := by rw [w107972, hf1, mul_one]
  have w220781 : ws i0 (∑ i ∈ Finset.univ.erase i0, a i • f i) < ws i0 (a i0 : F) := by
    refine Valuation.map_sum_lt _ hpos fun i hi => ?_
    have w802658 : i ≠ i0 := Finset.ne_of_mem_erase hi
    rw [w107972]
    rcases eq_or_ne (ws i0 (a i : F)) 0 with h0 | h0
    · rw [h0, zero_mul]; exact lt_of_le_of_ne zero_le (Ne.symm hpos)
    · calc ws i0 (a i : F) * ws i0 (f i) < ws i0 (a i : F) * 1 :=
            mul_lt_mul_of_pos_left (h2 i i0 (Ne.symm w802658)) (lt_of_le_of_ne zero_le (Ne.symm h0))
        _ ≤ ws i0 (a i0 : F) := by rw [mul_one]; exact hle i
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i • f i) (Finset.mem_univ i0)
  rw [hsum] at hsplit
  have he : a i0 • f i0 = -∑ i ∈ Finset.univ.erase i0, a i • f i :=
    eq_neg_of_add_eq_zero_left hsplit
  rw [← hT, he, Valuation.map_neg] at w220781
  exact lt_irrefl _ w220781

theorem w315747 {F : Type} [Field F] (S : Set (Valuation F Γ)) (N : ℕ)
    (hN : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) → m ≤ N) :
    ∃ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ S) ∧
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) ∧ ∀ w ∈ S, ∃ i, (ws i).IsEquiv w := by
  classical
  let P : ℕ → Prop := fun m => ∃ ws : Fin m → Valuation F Γ, (∀ i, ws i ∈ S) ∧
    (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j))
  have h0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨ws, hS, w713276⟩ : P (Nat.findGreatest P N) := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨_, ws, hS, w713276, ?_⟩
  intro w hw
  by_contra hc
  push Not at hc
  have hP1 : P (Nat.findGreatest P N + 1) := by
    refine ⟨Fin.snoc (α := fun _ => Valuation F Γ) ws w, ?_, ?_⟩
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · simpa only [Fin.snoc_castSucc] using hS i
      · simpa only [Fin.snoc_last] using hw
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
      · simp only [Fin.snoc_castSucc]
        exact w713276 i j (fun h => hij (by rw [h]))
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hc i
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact fun h => hc j h.symm
      · exact absurd rfl hij
  obtain ⟨ws', hS', hne'⟩ := hP1
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hN _ ws' hS' hne') ⟨ws', hS', hne'⟩

theorem w557272 {K F : Type} [Field K] [Field F] [Algebra K F] {t x : F}
    (ht : Transcendental K t) (hx : x ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Q P : Polynomial K, Q ≠ 0 ∧ x * Polynomial.aeval t Q = Polynomial.aeval t P := by
  rw [IntermediateField.mem_adjoin_simple_iff] at hx
  obtain ⟨r, s, rfl⟩ := hx
  by_cases hs : s = 0
  · exact ⟨1, 0, one_ne_zero, by simp [hs]⟩
  · have h0 : Polynomial.aeval t s ≠ 0 := fun h => ht ⟨s, hs, h⟩
    exact ⟨s, r, hs, div_mul_cancel₀ _ h0⟩

theorem w272422 {K F : Type} [Field K] [Field F] [Algebra K F] {t : F}
    (ht : Transcendental K t) (n : ℕ) (c : ℕ → F)
    (hc : ∀ i, c i ∈ IntermediateField.adjoin K ({t} : Set F)) :
    ∃ Δ : Polynomial K, Δ ≠ 0 ∧ ∀ i ∈ Finset.range n, ∃ b : Polynomial K,
      c i * Polynomial.aeval t Δ = Polynomial.aeval t b := by
  choose Q P hQ hP using fun i => w557272 ht (hc i)
  refine ⟨∏ i ∈ Finset.range n, Q i, Finset.prod_ne_zero_iff.mpr fun i _ => hQ i,
    fun i hi => ⟨P i * ∏ j ∈ (Finset.range n).erase i, Q j, ?_⟩⟩
  rw [← Finset.mul_prod_erase _ _ hi, map_mul, map_mul, ← mul_assoc, hP]

theorem w391244 {K F : Type} [Field K] [Field F] [Algebra K F] {t f : F}
    (ht : Transcendental K t) (hf : IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) f) :
    ∃ (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K), Δ ≠ 0 ∧
      (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0 := by
  classical
  have hi : IsIntegral (IntermediateField.adjoin K ({t} : Set F)) f := hf.isIntegral
  obtain ⟨q, w146431⟩ : ∃ q, q = minpoly (IntermediateField.adjoin K ({t} : Set F)) f := ⟨_, rfl⟩
  have hm : q.Monic := w146431 ▸ minpoly.monic hi
  have hq : f ^ q.natDegree + ∑ i ∈ Finset.range q.natDegree,
      algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i = 0 := by
    have h : Polynomial.aeval f q = 0 := w146431 ▸ minpoly.aeval _ f
    rw [hm.as_sum] at h
    simpa only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul,
      Polynomial.aeval_C] using h
  obtain ⟨Δ, hΔ, hb⟩ := w272422 ht q.natDegree
    (fun i => algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i))
    (fun i => (q.coeff i).2)
  choose! b hb using hb
  refine ⟨Δ, q.natDegree, fun i => b i * Δ ^ (q.natDegree - 1 - i), hΔ, ?_⟩
  have key : ∀ i ∈ Finset.range q.natDegree,
      Polynomial.aeval t (b i * Δ ^ (q.natDegree - 1 - i)) * (Polynomial.aeval t Δ * f) ^ i =
      Polynomial.aeval t Δ ^ q.natDegree *
        (algebraMap (IntermediateField.adjoin K ({t} : Set F)) F (q.coeff i) * f ^ i) := by
    intro i hi
    have w660186 := Finset.mem_range.mp hi
    have e : Polynomial.aeval t Δ ^ q.natDegree = Polynomial.aeval t Δ ^ (q.natDegree - 1 - i) *
        Polynomial.aeval t Δ ^ i * Polynomial.aeval t Δ := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [map_mul, map_pow, ← hb i hi, mul_pow, e]
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← mul_add, hq, mul_zero]

theorem w942333 {K F : Type} [NormedField K] [Field F] [Algebra K F] {t f : F}
    (Δ : Polynomial K) (n : ℕ) (a : ℕ → Polynomial K) (hΔ : Δ ≠ 0)
    (he : (Polynomial.aeval t Δ * f) ^ n + ∑ i ∈ Finset.range n,
        Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i = 0) :
    ∃ (D : F) (k : ℕ), (∀ w ∈ v878938 K t, w D = 1) ∧ D * f ∈ w176095 K t k := by
  classical
  obtain ⟨i0, w802658, hmax⟩ := Finset.exists_max_image Δ.support (fun i => ‖Δ.coeff i‖)
    (Polynomial.support_nonempty.2 hΔ)
  have hc0 : Δ.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 w802658
  refine ⟨algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ,
    (Finset.range n).sup fun i => (a i).natDegree, ?_, ?_⟩
  · intro w hw
    have hs : w (Polynomial.aeval t Δ) = w (algebraMap K F (Δ.coeff i0)) := by
      rw [hw.2 Δ]
      apply le_antisymm
      · exact Finset.sup_le fun i hi => (hw.1 _ _).2 (hmax i hi)
      · exact Finset.le_sup (f := fun m => w (algebraMap K F (Δ.coeff m))) w802658
    have w713276 : w (algebraMap K F (Δ.coeff i0)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc0
    rw [map_mul, hs, map_inv₀, map_inv₀, inv_mul_cancel₀ w713276]
  · apply w889401 n (fun i => a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i)))
    · intro i hi
      exact (Polynomial.natDegree_mul_C_le _ _).trans
        (Finset.le_sup (f := fun m => (a m).natDegree) (Finset.mem_range.2 hi))
    · have key : ∀ i ∈ Finset.range n,
          Polynomial.aeval t (a i * Polynomial.C ((Δ.coeff i0)⁻¹ ^ (n - i))) *
            (algebraMap K F (Δ.coeff i0)⁻¹ * Polynomial.aeval t Δ * f) ^ i =
          algebraMap K F (Δ.coeff i0)⁻¹ ^ n *
            (Polynomial.aeval t (a i) * (Polynomial.aeval t Δ * f) ^ i) := by
        intro i hi
        rw [map_mul, Polynomial.aeval_C, map_pow]
        conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
        ring
      rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_assoc, mul_pow, ← mul_add, he,
        mul_zero]

theorem w684374 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {t : F}
    {w : Valuation F Γ} (hw : w ∈ v878938 (PadicAlgCl 2) t) :
    w (algebraMap (PadicAlgCl 2) F 2) < 1 := by
  obtain ⟨hN, -⟩ := hw
  have h2 : ‖(2 : PadicAlgCl 2)‖ < 1 := by
    have e : (2 : PadicAlgCl 2) = algebraMap ℚ_[2] (PadicAlgCl 2) ((2 : ℕ) : ℚ_[2]) := by
      rw [map_natCast]; norm_num
    rw [e, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have h := (hN 1 2).not.2 (by rw [norm_one]; exact not_le.2 h2)
  rw [map_one, map_one] at h
  exact not_le.1 h

end w443752

theorem w443752 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    (hC : w030724 (PadicAlgCl 2) F) (t : F) (ht : Transcendental (PadicAlgCl 2) t) :
    ∃ E : Finset (ℕ × F), ∀ w ∈ v878938 (PadicAlgCl 2) t, ∃ q ∈ E,
      q.2 ∈ w176095 (PadicAlgCl 2) t q.1 ∧ Le (PadicAlgCl 2) t q.2 1 ∧ w q.2 = 1 ∧
      ∀ w' ∈ v878938 (PadicAlgCl 2) t, w' q.2 = 1 → w'.IsEquiv w := by
  classical
  obtain ⟨⟨t₀, -, w398238⟩, -⟩ := hC
  have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F :=
    w443752.w593856 w398238 (w443752.w835700 w398238 ht)
  have hr : ∀ w ∈ v878938 (PadicAlgCl 2) t, ∀ g, w875373 (w g) = 0 :=
    fun w hw g => w443752.w490119 hfin hw g
  have hn : ∀ w ∈ v878938 (PadicAlgCl 2) t, ∃ g : F, g ≠ 0 ∧ w g < 1 := fun w hw =>
    ⟨algebraMap (PadicAlgCl 2) F 2, (map_ne_zero (algebraMap (PadicAlgCl 2) F)).2 two_ne_zero,
      w443752.w684374 hw⟩
  have hbound : ∀ (m : ℕ) (ws : Fin m → Valuation F Γ), (∀ i, ws i ∈ v878938 (PadicAlgCl 2) t) →
      (∀ i j, i ≠ j → ¬ (ws i).IsEquiv (ws j)) →
      m ≤ Module.finrank (IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) F := by
    intro m ws hws w713276
    choose f hf1 hf2 using fun i =>
      w443752.w191461 ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) w713276 i
    have hli := w443752.w454795 ws hws f hf1 hf2
    simpa using hli.fintype_card_le_finrank
  obtain ⟨m, ws, hws, w713276, w264725⟩ := w443752.w315747 _ _ hbound
  choose f hf1 hf2 using fun i =>
    w443752.w191461 ws (fun i => hr _ (hws i)) (fun i => hn _ (hws i)) w713276 i
  choose Δ n a hΔ he using fun i =>
    w443752.w391244 ht (Algebra.IsAlgebraic.isAlgebraic (R :=
      IntermediateField.adjoin (PadicAlgCl 2) ({t} : Set F)) (f i))
  choose D k hD hk using fun i => w443752.w942333 (Δ i) (n i) (a i) (hΔ i) (he i)
  have hfi : ∀ i, ws i (f i) = 1 := fun i => by
    have h := (ws i).map_eq_of_sub_lt (x := 1) (y := f i) (by rw [map_one]; exact hf1 i)
    rwa [map_one] at h
  have w107972 : ∀ i, ∀ w' ∈ v878938 (PadicAlgCl 2) t, w' (D i * f i) = w' (f i) := fun i w' hw' => by
    rw [map_mul, hD i w' hw', one_mul]
  have hle : ∀ i, ∀ w' ∈ v878938 (PadicAlgCl 2) t, w' (f i) ≤ 1 := by
    intro i w' hw'
    obtain ⟨j, hj⟩ := w264725 w' hw'
    have h1 : ws j (f i) ≤ ws j 1 := by
      rw [map_one]
      by_cases hji : j = i
      · subst hji; exact (hfi j).le
      · exact (hf2 i j hji).le
    simpa using (hj (f i) 1).1 h1
  refine ⟨Finset.univ.image (fun i => (k i, D i * f i)), ?_⟩
  intro w hw
  obtain ⟨i, hi⟩ := w264725 w hw
  refine ⟨(k i, D i * f i), Finset.mem_image_of_mem _ (Finset.mem_univ i), hk i, ?_, ?_, ?_⟩
  · intro w' hw' c hc
    rw [w107972 i w' hw']
    have h1 : w' (algebraMap (PadicAlgCl 2) F 1) ≤ w' (algebraMap (PadicAlgCl 2) F c) :=
      (hw'.1 1 c).2 (by simpa using hc)
    rw [map_one, map_one] at h1
    exact (hle i w' hw').trans h1
  · show w (D i * f i) = 1
    rw [w107972 i w hw]
    refine le_antisymm (hle i w hw) ?_
    have h1 : ws i 1 ≤ ws i (f i) := by rw [hfi i, map_one]
    simpa using (hi 1 (f i)).1 h1
  · intro w' hw' h1
    rw [w107972 i w' hw'] at h1
    obtain ⟨j, hj⟩ := w264725 w' hw'
    have hji : j = i := by
      by_contra hji
      have h2 : w' 1 ≤ w' (f i) := by rw [h1, map_one]
      have h3 := (hj 1 (f i)).2 h2
      rw [map_one] at h3
      exact absurd (hf2 i j hji) (not_lt.2 h3)
    subst hji
    exact hj.symm.trans hi

theorem w209584 {γ : Γ} (h : 1 ≤ γ) : 0 ≤ w553964 γ := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    exact absurd h (not_le.2 zero_lt_one)
  rw [w968866 γ h0, v433296, v568652] at h
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem w428155 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T)
    (hn : ∀ x, v468383 (PadicAlgCl 2) (N.S x).w579066) (s t : F) (k : ℕ) (b c : PadicAlgCl 2)
    (u : Valuation F Γ) (hu : w877358 (PadicAlgCl 2) u) (hb : ‖b‖ ≤ 1) (hc : 1 ≤ ‖c‖)
    (hut : u (t - algebraMap (PadicAlgCl 2) F b) < 1)
    (hus : u (s - algebraMap (PadicAlgCl 2) F c) < 1)
    (hbase : t - algebraMap (PadicAlgCl 2) F b ∈ base)
    (w713276 : t - algebraMap (PadicAlgCl 2) F b ≠ 0) (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) :
    ∃ x, 0 ≤ lam (N.S x) s t k := by
  set g := t - algebraMap (PadicAlgCl 2) F b with hg
  obtain ⟨i, a, hIn, hiff⟩ := A.all u hu ⟨g, fun h0 => by
    have h1 := w129093 hu w713276 h0
    rw [h1] at hut
    exact lt_irrefl _ hut⟩
  have w573381 : u.IsEquiv ((A.H i).u a) := Valuation.isEquiv_of_val_le_one hiff
  have w618899 := ((A.H i).place a hIn).1
  have w429106 : (A.H i).u a g < 1 := w573381.lt_one_iff_lt_one.1 hut
  have w209328 : w875373 ((A.H i).u a g) ≠ 0 := fun h0 => by
    have h1 := w129093 w618899 w713276 h0
    rw [h1] at w429106
    exact lt_irrefl _ w429106
  obtain ⟨e, -, w890221⟩ := N.marks i a hIn ⟨g, hbase, w209328⟩
  obtain ⟨-, hE⟩ := w890221
  refine ⟨e.1, ?_⟩
  have hS := (N.S e.1).size e.2
  have hTs := hT (i, a)
  have w076920 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc
    linarith
  have hws : (N.S e.1).w e.2 s = (N.S e.1).w e.2 (algebraMap (PadicAlgCl 2) F c) :=
    (hE s hTs.1).2.2 c w076920 (w573381.lt_one_iff_lt_one.1 hus)
  have hs0 : 0 ≤ w553964 ((N.S e.1).w579066 s) := by
    rw [← hS s, hws, hS]
    apply w209584
    have := ((hn e.1) 1 c).2 (by simpa using hc)
    simpa using this
  have w846707 : w553964 ((N.S e.1).w579066 t) ≤ 0 := by
    rw [← hS t]
    by_cases w055743 : b = 0
    · have h1 : (A.H i).u a (t - 1 - algebraMap (PadicAlgCl 2) F (-1)) < 1 := by
        have : t - 1 - algebraMap (PadicAlgCl 2) F (-1) = g := by simp [hg, w055743]
        rw [this]
        exact w429106
      have h2 := (hE (t - 1) hTs.2.2).2.2 (-1) (neg_ne_zero.2 one_ne_zero) h1
      apply w042134
      have : t = (t - 1) + 1 := by ring
      rw [this]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [h2]
        simp
      · simp
    · have h2 := (hE t hTs.2.1).2.2 b w055743 w429106
      rw [h2, hS]
      apply w042134
      have := ((hn e.1) b 1).2 (by simpa using hb)
      simpa using this
  unfold lam
  rw [max_eq_left w846707, mul_zero, sub_zero]
  exact hs0

theorem w692908 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} {S : v895175 2 (PadicAlgCl 2) F D} (d : S.Dir) {g : F}
    (h : S.w579066 g ≤ 1) (ho : w875373 (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases w586492 : g = 0
  · simp [w586492]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 w586492
  have hx0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 w586492
  rw [w159508 hx0 one_ne_zero] at h
  rw [w159508 hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.w342915 g] at h'⟩

theorem w625825 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : v895175 2 (PadicAlgCl 2) F D) {t : F}
    (w217862 : ¬ (S.w579066 t = 1 ∧ ∀ c : PadicAlgCl 2, ¬ S.w579066 (t - algebraMap (PadicAlgCl 2) F c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.w579066 t) 1 with h | h | h
  · exact Or.inl fun d => (w500199 (S := S) d h).le
  · push_neg at w217862
    obtain ⟨c, hc⟩ := w217862 h
    left
    intro d
    have hc1 : S.w579066 (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.w579066.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (w500199 (S := S) d hc).le (w692908 d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using w197283 (S := S) d (show S.w579066 1 < S.w579066 t by simpa using h)

theorem w480210 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T) (hF : v078632 D) (t : F)
    (w592256 : Transcendental (PadicAlgCl 2) t) (h1 : (1 : F) ∈ base) (w802162 : t ∈ base)
    (hT : ∀ σ, t ∈ T σ) : ∃ x, w733592 (N.S x) t := by
  have hD : D t ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := hF.ker t h
    exact w592256 (by rw [hc]; exact isAlgebraic_algebraMap c)
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  by_contra hno
  have sg : ∀ x, (∀ d, (N.S x).w d t ≤ 1) ∨ ∀ d, 1 < (N.S x).w d t :=
    fun x => w625825 (N.S x) fun h => hno ⟨x, h⟩
  obtain ⟨x, d, hx⟩ := N.full t w802162 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := N.full 1 h1 t w802162 (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have step : ∀ y z, (∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) →
      ((∀ d, (N.S y).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    rintro y z ⟨e1, e2, he⟩
    obtain ⟨-, len, -, hl⟩ := N.edge _ _ he
    have key := (hl t (hT _)).2.2
    constructor
    · intro hy
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (key.1 (hy e1))
    · intro hz
      exact (sg y).resolve_right fun h => not_le.2 (h e1) (key.2 (hz e2))
  have w264725 : ∀ z, ((∀ d, (N.S N.root).w d t ≤ 1) ↔ ∀ d, (N.S z).w d t ≤ 1) := by
    intro z
    have hz := N.conn z
    induction hz with
    | refl => exact Iff.rfl
    | tail _ hyz ih => exact ih.trans (step _ _ hyz)
  have w322294 : ∀ d, (N.S x).w d t ≤ 1 := (sg x).resolve_right fun h => lt_asymm hx (h d)
  exact not_lt.2 ((w264725 x').1 ((w264725 x).2 w322294) d') hx'

theorem w481355 {γ : Γ} (h : 1 < γ) : 0 ≤ w553964 γ := by
  have h0 : γ ≠ 0 := (zero_lt_one.trans h).ne'
  have h1 := not_le.2 h
  rw [w968866 γ h0, v433296, v568652] at h1
  push_neg at h1
  exact h1.1

theorem w322809 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : v895175 2 (PadicAlgCl 2) F D) (d : S.Dir) {g : F}
    (h : S.w579066 g ≤ 1) (ho : w875373 (S.w d g) = 0) : S.w d g ≤ 1 := by
  by_cases w586492 : g = 0
  · simp [w586492]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 w586492
  have hx0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 w586492
  rw [w159508 hx0 one_ne_zero] at h
  rw [w159508 hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.w342915 g] at h'⟩

theorem w418661 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {D : Derivation (PadicAlgCl 2) F F} (S : v895175 2 (PadicAlgCl 2) F D) {t : F}
    (w217862 : ¬ w733592 S t) : (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.w579066 t) 1 with h | h | h
  · exact Or.inl fun d => (w500199 S d h).le
  · have hc : ∃ c : PadicAlgCl 2, S.w579066 (t - algebraMap (PadicAlgCl 2) F c) < 1 := by
      by_contra hn
      push_neg at hn
      exact w217862 ⟨h, fun c => not_lt.2 (hn c)⟩
    obtain ⟨c, hc⟩ := hc
    left
    intro d
    have hc1 : S.w579066 (algebraMap (PadicAlgCl 2) F c) ≤ 1 := by
      have := S.w579066.map_sub t (t - algebraMap (PadicAlgCl 2) F c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - algebraMap (PadicAlgCl 2) F c) (algebraMap (PadicAlgCl 2) F c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (w500199 S d hc).le (w322809 S d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using w197283 S d (show S.w579066 1 < S.w579066 t by simpa using h)

theorem w237511 {F : Type} [Field F] (w : Valuation F Γ) {s t : F} (hs : s ≠ 0)
    (ht : t ≠ 0) (k : ℕ) : w875373 (w (s * t ^ (-(k : ℤ)))) = w875373 (w s) - k * w875373 (w t) := by
  have e1 := w968866 (w s) ((Valuation.ne_zero_iff w).2 hs)
  have e2 := w968866 (w t) ((Valuation.ne_zero_iff w).2 ht)
  rw [map_mul, map_zpow₀, e1, e2, w741759, v935861]
  simp only [w318744]
  ring

theorem w749322 {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (hsum : ∑ᶠ d, f d = 0) (hnn : ∀ d, 0 ≤ f d) (d : α) : f d = 0 :=
  le_antisymm (hsum ▸ single_le_finsum d hfin hnn) (hnn d)

theorem w694769 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F] {u : Valuation F Γ}
    (hu : w877358 (PadicAlgCl 2) u) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) {k : ℕ}
    (h : u s ≤ u t ^ k) : k * w875373 (u t) ≤ w875373 (u s) := by
  rw [w968866 (u s) ((Valuation.ne_zero_iff _).2 hs), w968866 (u t) ((Valuation.ne_zero_iff _).2 ht),
    hu.1, hu.1, ← zpow_natCast, w741759, v568652] at h
  rcases h with h | ⟨-, h⟩
  · simp at h
  · exact h

theorem w659450 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : (N.S x).w d t ≤ 1) :
    ∃ len : ℝ, 0 < len ∧
      lam (N.S e'.1) s t k = lam (N.S x) s t k - len * w875373 ((N.S x).w d s) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, w344415, -⟩ := hg s (hT _).1
  obtain ⟨-, -, w000344⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have ex : w553964 ((N.S x).w579066 t) ≤ 0 := by rw [← (N.S x).size d t]; exact w042134 h1
  have w445233 : w553964 ((N.S e'.1).w579066 t) ≤ 0 := by
    rw [← (N.S e'.1).size e'.2 t]; exact w042134 (w000344.1 h1)
  have w410163 : w553964 ((N.S e'.1).w579066 s) = w553964 ((N.S x).w579066 s) - len * w875373 ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact w344415
  unfold lam
  rw [max_eq_left ex, max_eq_left w445233, w410163]
  ring

theorem w691786 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T) {s t : F} {k : ℕ}
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) {x : N.V} {d : (N.S x).Dir}
    {e' : Σ y, (N.S y).Dir} (he : N.Edge ⟨x, d⟩ e') (h1 : 1 < (N.S x).w d t) :
    ∃ len : ℝ, 0 < len ∧ lam (N.S e'.1) s t k =
      lam (N.S x) s t k - len * (w875373 ((N.S x).w d s) - k * w875373 ((N.S x).w d t)) := by
  obtain ⟨-, len, hlen, hg⟩ := N.edge _ _ he
  obtain ⟨-, w344415, -⟩ := hg s (hT _).1
  obtain ⟨-, w342257, w000344⟩ := hg t (hT _).2.1
  refine ⟨len, hlen, ?_⟩
  have w860464 : 1 < (N.S e'.1).w e'.2 t := lt_of_not_ge fun h => not_le.2 h1 (w000344.2 h)
  have ex : 0 ≤ w553964 ((N.S x).w579066 t) := by
    rw [← (N.S x).size d t]; exact w481355 h1
  have w445233 : 0 ≤ w553964 ((N.S e'.1).w579066 t) := by
    rw [← (N.S e'.1).size e'.2 t]; exact w481355 w860464
  have w410163 : w553964 ((N.S e'.1).w579066 s) = w553964 ((N.S x).w579066 s) - len * w875373 ((N.S x).w d s) := by
    rw [← (N.S e'.1).size e'.2 s, ← (N.S x).size d s]; exact w344415
  have w368920 : w553964 ((N.S e'.1).w579066 t) = w553964 ((N.S x).w579066 t) - len * w875373 ((N.S x).w d t) := by
    rw [← (N.S e'.1).size e'.2 t, ← (N.S x).size d t]; exact w342257
  unfold lam
  rw [max_eq_right ex, max_eq_right w445233, w410163, w368920]
  ring

theorem w747614 {F : Type} [Field F] [Algebra (PadicAlgCl 2) F]
    {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F} {A : v420879 l D}
    {base : Set F} {T : A.I × PadicAlgCl 2 → Set F} (N : v394223 A base T) (s t : F) (k : ℕ)
    (hs0 : s ≠ 0) (w846707 : t ≠ 0) (w718680 : s ∈ base) (w802162 : t ∈ base)
    (hT : ∀ σ, s ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ) (w127178 : s ∈ w176095 (PadicAlgCl 2) t k) (x : N.V)
    (hmax : ∀ y, lam (N.S y) s t k ≤ lam (N.S x) s t k) (w217862 : ¬ w733592 (N.S x) t) :
    ∀ d y d', N.Edge ⟨x, d⟩ ⟨y, d'⟩ → lam (N.S y) s t k = lam (N.S x) s t k := by
  intro d y d' he
  have w618899 : ∀ (i : A.I) (a : PadicAlgCl 2), w231743 (A.c i) a → w877358 (PadicAlgCl 2) ((A.H i).u a) :=
    fun i a h => ((A.H i).place a h).1
  rcases w418661 (N.S x) w217862 with h1 | h1
  · have hnn : ∀ d0, 0 ≤ w875373 ((N.S x).w d0 s) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', w681963⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · obtain ⟨len, hlen, hl⟩ := w659450 N hT w681963 (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push_neg at hneg
        have w444464 : ((w875373 ((N.S x).w d0 s) : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
        linarith [mul_neg_of_pos_of_neg hlen w444464]
      · exact hw s fun b hb => (w129093 (w618899 _ b (hP b hb).1) hs0 ((hP b hb).2 s w718680)).le
      · have hu := w618899 _ _ hIn
        obtain ⟨w936555, -, -⟩ := hT' s (hT _).1
        obtain ⟨-, hut, -⟩ := hT' t (hT _).2.1
        have hus := w127178 _ hu
        rw [max_eq_left (hut (h1 d0)), one_pow] at hus
        have w682246 : w875373 ((N.S x).w d0 s) = _ := w936555
        rw [w682246]
        exact (v884831 _ (hu.1 s)).1 hus
    have h0 := w749322 _ ((N.S x).fin s) ((N.S x).sum s) hnn d
    obtain ⟨len, -, hl⟩ := w659450 N hT he (h1 d)
    rw [h0, Int.cast_zero, mul_zero, sub_zero] at hl
    exact hl
  · have hf : ∀ w : Valuation F Γ, w875373 (w (s * t ^ (-(k : ℤ)))) = w875373 (w s) - k * w875373 (w t) :=
      fun w => w237511 w hs0 w846707 k
    have hnn : ∀ d0, 0 ≤ w875373 ((N.S x).w d0 (s * t ^ (-(k : ℤ)))) := by
      intro d0
      rcases N.kinds ⟨x, d0⟩ with ⟨e', w681963⟩ | ⟨P, hP, hw⟩ | ⟨hIn, hT'⟩
      · rw [hf]
        obtain ⟨len, hlen, hl⟩ := w691786 N hT w681963 (h1 d0)
        have hm := hmax e'.1
        by_contra hneg
        push_neg at hneg
        have w444464 : ((w875373 ((N.S x).w d0 s) - k * w875373 ((N.S x).w d0 t) : ℤ) : ℝ) < 0 := by
          exact_mod_cast hneg
        push_cast at w444464
        linarith [mul_neg_of_pos_of_neg hlen w444464]
      · refine hw _ fun b hb => ?_
        have hu := w618899 _ b (hP b hb).1
        rw [map_mul, map_zpow₀, w129093 hu hs0 ((hP b hb).2 s w718680),
          w129093 hu w846707 ((hP b hb).2 t w802162)]
        simp
      · have hu := w618899 _ _ hIn
        obtain ⟨w936555, -, -⟩ := hT' s (hT _).1
        obtain ⟨w782733, -, -⟩ := hT' t (hT _).2.1
        obtain ⟨w122121, -, -⟩ := hT' (t - 1) (hT _).2.2
        have w682246 : w875373 ((N.S x).w d0 s) = _ := w936555
        have w794812 : w875373 ((N.S x).w d0 t) = _ := w782733
        have w965737 : w875373 ((N.S x).w d0 (t - 1)) = _ := w122121
        have w038255 : 1 ≤ (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 t := by
          by_contra hlt
          push_neg at hlt
          have e1 : (A.H (N.src ⟨x, d0⟩).1).u (N.src ⟨x, d0⟩).2 (t - 1) = 1 := by
            rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one]
          have e2 : (N.S x).w d0 (t - 1) = (N.S x).w d0 t :=
            Valuation.map_sub_eq_of_lt_left _ (by rw [map_one]; exact h1 d0)
          refine hlt.ne (w129093 hu w846707 ?_)
          rw [← w794812, ← e2, w965737, e1, v433296, w318744]
        rw [hf, w682246, w794812]
        have hus := w127178 _ hu
        rw [max_eq_right w038255] at hus
        linarith [w694769 hu hs0 w846707 hus]
    have h0 := w749322 _ ((N.S x).fin _) ((N.S x).sum _) hnn d
    rw [hf] at h0
    obtain ⟨len, -, hl⟩ := w691786 N hT he (h1 d)
    have w918091 : ((w875373 ((N.S x).w d s) : ℝ) - k * w875373 ((N.S x).w d t)) = 0 := by exact_mod_cast h0
    rw [w918091, mul_zero, sub_zero] at hl
    exact hl

theorem w332067 {V : Type} (R : V → V → Prop) (hsymm : ∀ x y, R x y → R y x)
    {a b : V} (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih

theorem w551957 {V : Type} [Finite V] (R : V → V → Prop) (root : V)
    (hsymm : ∀ x y, R x y → R y x) (hconn : ∀ x, Relation.ReflTransGen R root x) (f : V → ℝ)
    (G : V → Prop) (hG : ∃ x, G x)
    (w424931 : ∀ x, (∀ y, f y ≤ f x) → ¬ G x → ∀ y, R x y → f y = f x) :
    ∃ x, G x ∧ ∀ y, f y ≤ f x := by
  classical
  obtain ⟨x0, hx0⟩ := hG
  obtain ⟨m, hm⟩ : ∃ m, ∀ y, f y ≤ f m := by
    haveI := Fintype.ofFinite V
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ f ⟨x0, Finset.mem_univ _⟩
    exact ⟨m, fun y => hm y (Finset.mem_univ _)⟩
  by_contra hno
  have key : ∀ x, (∀ y, f y ≤ f x) → ¬ G x := fun x hx hg => hno ⟨x, hg, hx⟩
  have w689599 : Relation.ReflTransGen R m x0 :=
    (w332067 R hsymm (hconn m)).trans (hconn x0)
  have w264725 : ∀ z, Relation.ReflTransGen R m z → ∀ y, f y ≤ f z := by
    intro z hz
    induction hz with
    | refl => exact hm
    | tail _ hbc ih =>
      intro y
      rw [w424931 _ ih (key _ ih) _ hbc]
      exact ih y
  exact key x0 (w264725 x0 w689599) hx0

theorem w971796 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := by
  have h := PadicAlgCl.norm_extends (p := 2) ((2 : ℕ) : ℚ_[2])
  rw [map_natCast, Padic.norm_p] at h
  rw [show (2 : PadicAlgCl 2) = ((2 : ℕ) : PadicAlgCl 2) by norm_num, h]
  norm_num

end w067116

namespace w067116

theorem w558033 (hSp : v816579) (hN : w790453) (w641307 : w559789.w514921) {F : Type} [Field F]
    [Algebra (PadicAlgCl 2) F] {l : PadicAlgCl 2 → PadicAlgCl 2} {D : Derivation (PadicAlgCl 2) F F}
    (A : v420879 l D) (hA : A.w514595) (hF : v078632 D) (hC : w030724 (PadicAlgCl 2) F) : w386538 D := by
  classical
  intro base w982453 hb ht
  let ι := algebraMap (PadicAlgCl 2) F
  let Q : Set F := (fun q : F × F => q.1 / q.2) '' (base ×ˢ base)
  have hQ : Q.Finite := (hb.prod hb).image _
  let E : F → Finset (ℕ × F) := fun t =>
    if h : Transcendental (PadicAlgCl 2) t then (w443752 hC t h).choose else ∅
  let w878538 : F → F → PadicAlgCl 2 := fun t s =>
    if h : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), w877358 (PadicAlgCl 2) u ∧
      u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (s - ι c) < 1 ∧ 1 ≤ ‖c‖ then h.choose else 0
  let X : Set F := ⋃ t ∈ Q, ⋃ q ∈ (E t : Set (ℕ × F)), ({t, q.2, t - ι (w878538 t q.2), t - 1} : Set F)
  have hX : X.Finite := hQ.biUnion fun t _ => (E t).finite_toSet.biUnion fun q _ =>
    (((Set.finite_singleton _).insert _).insert _).insert _
  let base' : Set F := insert 1 (base ∪ X)
  have hb' : base'.Finite := (hb.union hX).insert _
  have hsub : base ⊆ base' := fun g hg => Set.mem_insert_of_mem _ (Or.inl hg)
  let cand : A.I × PadicAlgCl 2 → F → Finset (PadicAlgCl 2) := fun σ g =>
    (w876060 A hA σ g).choose
  let T : A.I × PadicAlgCl 2 → Set F := fun σ => w982453 ((A.H σ.1).δ σ.2) ∪ X ∪
    ⋃ g ∈ w982453 ((A.H σ.1).δ σ.2), (fun c => g - ι c) '' (cand σ g : Set (PadicAlgCl 2))
  have hT : ∀ σ, (T σ).Finite := fun σ => ((ht _).union hX).union ((ht _).biUnion fun g _ =>
    (cand σ g).finite_toSet.image _)
  have w684682 : ∀ σ, w982453 ((A.H σ.1).δ σ.2) ⊆ T σ := fun σ g hg => Or.inl (Or.inl hg)
  have w029736 : ∀ σ, X ⊆ T σ := fun σ g hg => Or.inl (Or.inr hg)
  obtain ⟨N⟩ := hN 2 F D l A hF base' T hb' hT
  have hn : ∀ x, v468383 (PadicAlgCl 2) (N.S x).w579066 := fun x => w083518 N x
  have w740289 : ∀ (x : N.V) (d : (N.S x).Dir) (c : PadicAlgCl 2), ‖c‖ < 1 → (N.S x).w d (ι c) < 1 := by
    intro x d c hc
    refine w500199 (N.S x) d ?_
    have : ¬ (N.S x).w579066 (ι 1) ≤ (N.S x).w579066 (ι c) := fun h => (not_le.2 hc) (by simpa using (hn x 1 c).1 h)
    simpa [ι] using lt_of_not_ge this
  refine ⟨w040329 hF hsub w684682 N, ⟨v537254 hF hsub w684682 N⟩,
    fun x => ⟨w485516 w641307 A hA hF N x, hn x⟩, ?_, ?_⟩
  · intro g hg h hh w hw
    have w351318 : g / h ∈ Q := ⟨(g, h), ⟨hg, hh⟩, rfl⟩
    by_cases w592256 : Transcendental (PadicAlgCl 2) (g / h)
    swap
    · obtain ⟨c, hc⟩ := hC.2 (g / h) (not_not.1 w592256)
      rw [← hc] at hw
      exact (w499927 hw).elim
    set t := g / h with w467053
    obtain ⟨q, w880555, w094685, w423175, hq3, hq4⟩ := (w443752 hC t w592256).choose_spec w hw
    have w729224 : q ∈ E t := by simp only [E, dif_pos w592256]; exact w880555
    have h2 : ‖(2 : PadicAlgCl 2)‖ = 1 / 2 := w971796
    have hspec : Spec (PadicAlgCl 2) t := by
      have := hSp (PadicAlgCl 2) F D ![t, t, t, t] 0 h2 hC (by simpa using w592256)
      simpa using this
    have hnlt : ¬ v574918 (PadicAlgCl 2) t q.2 1 := by
      rintro ⟨r, hr, hle⟩
      obtain ⟨c, hc1, w009678⟩ := w996636 h2 hr
      have h3 := hle w hw c hc1
      rw [hq3] at h3
      have h4 : ¬ w (ι 1) ≤ w (ι c) := fun h' => (not_le.2 w009678) (by simpa using (hw.1 1 c).1 h')
      exact h4 (by simpa [ι] using h3)
    obtain ⟨u0, w277002, c0, hu0, hut, w055743, hus, hc0⟩ := hspec.w795022 q.1 q.2 w094685 hnlt
    have w033051 : ∃ b : PadicAlgCl 2, ∃ (u : Valuation F Γ) (c : PadicAlgCl 2), w877358 (PadicAlgCl 2) u ∧
        u (t - ι b) < 1 ∧ ‖b‖ ≤ 1 ∧ u (q.2 - ι c) < 1 ∧ 1 ≤ ‖c‖ :=
      ⟨w277002, u0, c0, hu0, hut, w055743, hus, hc0⟩
    have w066832 : w878538 t q.2 = w033051.choose := by simp only [w878538, dif_pos w033051]
    obtain ⟨u1, c1, hu1, w112322, hb1, w294362, hc1⟩ := w033051.choose_spec
    rw [← w066832] at w112322 hb1
    have hXm : ∀ y ∈ ({t, q.2, t - ι (w878538 t q.2), t - 1} : Set F), y ∈ X := fun y hy =>
      Set.mem_iUnion₂.2 ⟨t, w351318, Set.mem_iUnion₂.2 ⟨q, w729224, hy⟩⟩
    have w178899 : t ∈ X := hXm _ (by simp)
    have hXs : q.2 ∈ X := hXm _ (by simp)
    have w755456 : t - ι (w878538 t q.2) ∈ X := hXm _ (by simp)
    have hX1 : t - 1 ∈ X := hXm _ (by simp)
    have hB : ∀ y ∈ X, y ∈ base' := fun y hy => Set.mem_insert_of_mem _ (Or.inr hy)
    have hTm : ∀ σ, q.2 ∈ T σ ∧ t ∈ T σ ∧ t - 1 ∈ T σ := fun σ =>
      ⟨w029736 σ hXs, w029736 σ w178899, w029736 σ hX1⟩
    have w846707 : t ≠ 0 := fun h0 => w592256 (by rw [h0]; exact isAlgebraic_zero)
    have w311639 : t - ι (w878538 t q.2) ≠ 0 := fun h0 => w592256 (by
      rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
    have hs0 : q.2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hq3; exact zero_ne_one hq3
    obtain ⟨x1, hx1⟩ := w428155 N hn q.2 t q.1 (w878538 t q.2) c1 u1 hu1 hb1 hc1 w112322 w294362
      (hB _ w755456) w311639 hTm
    haveI := N.finite
    obtain ⟨x, hxs, w122750⟩ := w551957 (fun y z => ∃ d d', N.Edge ⟨y, d⟩ ⟨z, d'⟩) N.root
      (fun y z ⟨d, d', he⟩ => ⟨d', d, N.symm _ _ he⟩) N.conn (fun y => lam (N.S y) q.2 t q.1)
      (fun y => w733592 (N.S y) t)
      (w480210 N hF t w592256 (Set.mem_insert _ _) (hB _ w178899) fun σ => w029736 σ w178899)
      (fun y hy hny z ⟨d, d', he⟩ => w747614 N q.2 t q.1 hs0 w846707 (hB _ hXs) (hB _ w178899) hTm w094685
        y hy hny d z d' he)
    have hgx : (N.S x).w579066 ∈ v878938 (PadicAlgCl 2) t := w324983 _ (hn x) hxs.1 hxs.2
    have w605702 : lam (N.S x) q.2 t q.1 = w553964 ((N.S x).w579066 q.2) := by
      simp [lam, hxs.1, v433296, w857264]
    have w399561 : (N.S x).w579066 q.2 ≤ 1 := by
      have := w423175 _ hgx 1 (by simp)
      simpa using this
    have hlg : w553964 ((N.S x).w579066 q.2) = 0 :=
      le_antisymm (w042134 w399561) (by have := w122750 x1; linarith)
    have w860464 : (N.S x).w579066 q.2 = 1 :=
      w225754 ((Valuation.ne_zero_iff _).2 hs0) hlg ((N.S x).w342915 _)
    exact ⟨x, hq4 _ hgx w860464⟩
  · intro e e' hE g hg c hle hlt
    obtain ⟨hs, len, hlen, hl⟩ := N.edge e e' hE
    have hδ : (N.S e.1).δ e.2 = (A.H (N.src e).1).δ (N.src e).2 := (N.w617739 e).2.1
    have hg' : g ∈ w982453 ((A.H (N.src e).1).δ (N.src e).2) := by rw [← hδ]; exact hg
    obtain ⟨c', w721799, hcc, w452267⟩ := (w876060 A hA (N.src e) g).choose_spec ((N.S e.1).w e.2)
      (N.w617739 e).1 ((N.S e.1).const e.2) (w740289 e.1 e.2) ((N.S e.1).value e.2) hle c hlt
    have hmem : g - ι c' ∈ T (N.src e) :=
      Or.inr (Set.mem_iUnion₂.2 ⟨g, hg', ⟨c', w721799, rfl⟩⟩)
    have hlt' : (N.S e'.1).w e'.2 (g - ι c') < 1 := by
      by_cases h0 : g - ι c' = 0
      · rw [h0, map_zero]; exact zero_lt_one
      obtain ⟨w802905, w538570, w179563⟩ := hl _ hmem
      exact w650987 len ((Valuation.ne_zero_iff _).2 h0) w802905 w538570 w179563 w452267
    have hcs : (N.S e'.1).w e'.2 (ι (c' - c)) < 1 := w740289 e'.1 e'.2 _ (by rwa [norm_sub_rev])
    have he : g - ι c = (g - ι c') + ι (c' - c) := by rw [map_sub]; ring
    show (N.S e'.1).w e'.2 (g - ι c) < 1
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt' hcs)

end w067116

theorem w067116 : w683536 := by
  intro hSp hN w641307 p _ F _ _ D hp l A hA hF hC
  subst hp
  exact w067116.w558033 hSp hN w641307 A hA hF hC

end w439130.w208215
