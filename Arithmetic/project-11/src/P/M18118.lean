import P.M09481

section

noncomputable section
namespace w403962.w926509
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial

section lift
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {F : MvPolynomial (Fin 2) ℤ}

theorem w000596 (hW : w780991) {A : v129527 (w080701.w702044 p) (w635352 n)} {t : ℝ}
    (hA : A ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) t) :
    ∃ E₀ ∈ w360719 p (w857415 n) (w080701.w702044 p) (w092745 (w941826 0 1) 1) t,
        w950443 p n F E₀ = w124469 p n A := by
  have w000881 : (w950443 p n F).comp (ev (w080701.w702044 p) (fun _ : Unit => n) fun _ => w822296 p n) =
      (w124469 p n).comp
          (ev (w080701.w702044 p) (fun _ : Unit => n) fun _ => w419294 p n F) := by
    refine MvPolynomial.algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ev, ev, aeval_X, aeval_X]
    exact (w398728 p n F u.2).trans (WittVector.map_coeff _ _ _)
  have hφ : ∀ u : v973332 fun _ : Unit => n, (w822296 p n).coeff u.1.2 ∈
      w548977 p (w857415 n) (w080701.w702044 p) (w092745 (w941826 0 1) 1)
              ((1 : Unit → ℝ) u.1.1 * w269440 p u) := by
    intro u
    have h := w849049 (p := p) (n := n) hW 1 (w := w092745 (w941826 0 1) 1)
        (by simp [w092745, w941826])
      (by simp [w092745]) u.2
    rw [Nat.cast_one, one_mul] at h
    show _ ∈ w548977 _ _ _ _ (1 * ((p : ℝ) ^ (u.1.2 + 1) / (p : ℝ) ^ n))
    rw [one_mul]
    exact h
  have hA' : A ∈ Submodule.span (v129527 (w080701.w702044 p) (w635352 n))
      ((w360719 p (fun _ : Unit => n) (w080701.w702044 p) 1 t).map
        (ev (w080701.w702044 p) (fun _ : Unit => n) fun _ => w419294 p n F).toLinearMap : Set _) := hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 (SetLike.mem_coe.1 hx)
    exact ⟨ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w822296 p n) q,
      w206338 (fun u => (w822296 p n).coeff u.1.2) 1 hφ hq, AlgHom.congr_fun w000881 q⟩
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    obtain ⟨E₂, h₂, e₂⟩ := hy
    exact ⟨E₁ + E₂, add_mem h₁ h₂, by rw [map_add, map_add, e₁, e₂]⟩
  | smul a x _ hx =>
    obtain ⟨E₁, h₁, e₁⟩ := hx
    have h₀ : w363533 p n a ∈ w360719 p (w857415 n) (w080701.w702044 p) (w092745
        (w941826 0 1) 1) 0 :=
      w910113.2 fun b _ => w073840 (w024525 (w386793 le_rfl zero_le_one)
          zero_le_one) b
    have h₂ := w262550 h₀ h₁
    rw [zero_add] at h₂
    exact ⟨w363533 p n a * E₁, h₂, by rw [map_mul, e₁, w143778,
        smul_eq_mul, map_mul]⟩

theorem w866886 (hW : w780991) {d : ℕ} (hF : F.IsHomogeneous d)
    {A : v129527 (w080701.w702044 p) (w635352 n)} {E t : ℝ} (w120795 : A ∈ w548977 p (w635352 n) (w080701.w702044 p) 1 E)
    (hA : A ∈ w295227 p (w080701.w702044 p) (w635352 n) n (w419294 p n F) t) :
    ∃ E₁, E₁ ∈ w548977 p (w857415 n) (w080701.w702044 p) (w092745 (w941826 1 d) d) E ∧
      E₁ ∈ w360719 p (w857415 n) (w080701.w702044 p) (w092745 (w941826 0 1) 1) t ∧
          w950443 p n F E₁ = w124469 p n A := by
  classical
  obtain ⟨E₀, w636585, hψ⟩ := w000596 hW hA
  have w329077 : ∀ v, w446042 p n F v ∈ w548977 p (fun _ : Fin 3 => n) (w080701.w702044 p) (w941826
      1 d)
      (w092745 (w941826 1 d) d v.1.1 * w269440 p v) := by
    rintro ⟨⟨_ | l, j⟩, hj⟩
    · rw [w352773]
      have h := w280822 (p := p) hW hF hj
      rw [mul_div_assoc] at h
      exact h
    · rw [w183444]
      have h := w270500.w236240 (p := p) (K := w080701.w702044 p) (ω := w941826 1 d)
        (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
  have w220495 : ∀ (a : v174850 (w857415 n)) (x : w080701.w702044 p), w950443 p n F (monomial a x) ∈
      w548977 p (fun _ : Fin 3 => n) (w080701.w702044 p) (w941826 1 d)
              (v957260 p (w092745 (w941826 1 d) d) a) :=
    fun a x => w506493 _ _ w329077 a x
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = ∑ a ∈ E₀.support.filter
      (fun a => v957260 p (w092745 (w941826 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = ∑ a ∈ E₀.support.filter
      (fun a => ¬ v957260 p (w092745 (w941826 1 d) d) a = E),
      monomial a (E₀.coeff a) := ⟨_, rfl⟩
  have hsum : w950443 p n F S₁ + w950443 p n F S₂ = w124469 p n A := by
    rw [← map_add, hS₁, hS₂, Finset.sum_filter_add_sum_filter_not, ← E₀.as_sum, hψ]
  have h1 : w950443 p n F S₁ ∈ w548977 p (fun _ : Fin 3 => n) (w080701.w702044 p) (w941826 1 d) E := by
    rw [hS₁, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : v957260 p (w092745 (w941826 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact w220495 a _
  have h2 : ∀ b ∈ (w950443 p n F S₂).support, v957260 p (w941826 1 d) b ≠ E := by
    have hmem : w950443 p n F S₂ ∈ restrictSupport
        (w080701.w702044 p) {b | v957260 p (w941826 1 d) b ≠ E} := by
      rw [hS₂, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hd : ¬ v957260 p (w092745 (w941826 1 d) d) a = E := (Finset.mem_filter.1 ha).2
      refine (mem_restrictSupport_iff _).2 fun b hb => ?_
      show v957260 p (w941826 1 d) b ≠ E
      rw [w423200.1 (w220495 a _) b hb]
      exact hd
    exact fun b hb => (mem_restrictSupport_iff _).1 hmem (Finset.mem_coe.2 hb)
  have w246726 : w124469 p n A ∈ w548977 p (fun _ : Fin 3 => n) (w080701.w702044 p)
      (w941826 1 d) E :=
    w959188 (p := p) (K := w080701.w702044 p) (dep := fun _ : Fin 3 => n) (w305083 := w635352 n)
      (φ := Fin.castSucc) (ω := w941826 1 d) (c := 1) (fun _ => rfl)
      (fun k => by fin_cases k <;> simp [w941826, Fin.ext_iff]) w120795
  have h3 : w950443 p n F S₂ = w124469 p n A - w950443 p n F S₁ := by
    rw [← hsum, add_sub_cancel_left]
  have h4 : w950443 p n F S₂ = 0 :=
    w178287 (h3 ▸ Submodule.sub_mem _ w246726 h1) h2
  refine ⟨S₁, ?_, ?_, ?_⟩
  · rw [hS₁]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hd : v957260 p (w092745 (w941826 1 d) d) a = E := (Finset.mem_filter.1 ha).2
    rw [← hd]
    exact w636129 _ a _
  · rw [hS₁]
    exact Submodule.sum_mem _ fun a ha =>
      w543040 (w636129 _ a _) (w910113.1 w636585 a (Finset.mem_filter.1 ha).1)
  · rw [← hsum, h4, add_zero]

theorem w793513 {k : ℕ} {E : ℝ} (a : v174850 (w857415 n)) (x : w080701.w702044 p)
    (h1 : 1 ≤ v957260 p (w092745 0 1) a) (hk : v957260 p (w092745 0 1) a ≤ k) (hE : v957260 p
        (w092745 1 0) a ≤ E) :
    w950443 p n F (monomial a x) ∈
      w783971 p (w080701.w702044 p) n k (w597723 p n F) * w271546 p (fun _ : Fin 3 => n)
          (w080701.w702044 p) 1 E := by
  have hrel : w446042 p n F =
      fun v => ev (w080701.w702044 p) (fun _ : Unit => n) (w597723 p n F) (w807755 p n v)
          * w033935 p n v := rfl
  rw [w950443, hrel, w175114]
  refine Submodule.mul_mem_mul ?_ ?_
  · have hg : aeval
      (fun v => ev (w080701.w702044 p) (fun _ : Unit => n) (w597723 p n F) (w807755 p n v))
        (monomial a (1 : w080701.w702044 p)) =
          ev (w080701.w702044 p) (fun _ : Unit => n) (w597723 p n F)
              (aeval (w807755 p n) (monomial a (1 : w080701.w702044 p))) :=
      by simp only [aeval_monomial, Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    have hφ : ∀ v, w807755 p n v ∈ w548977 p (fun _ : Unit => n) (w080701.w702044 p) 1
        (w092745 0 1 v.1.1 * w269440 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · have h := w270500.w236240 (p := p) (K := w080701.w702044 p) (dep := fun _ : Unit => n)
          (ω := (1 : Unit → ℝ))
          ⟨((), j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
      · show (1 : v129527 _ _) ∈ w548977 _ _ _ _ (0 * w269440 p _)
        rw [zero_mul, ← C_1]
        exact w437005 _ 1
    have hq := w506493 (w807755 p n) (w092745 0 1) hφ a (1 : w080701.w702044 p)
    have hmem : ev (w080701.w702044 p) (fun _ : Unit => n) (w597723 p n F)
        (aeval (w807755 p n) (monomial a (1 : w080701.w702044 p))) ∈
        w783971 p (w080701.w702044 p) n k (w597723 p n F) :=
      Submodule.mem_map_of_mem
          (f := (ev (w080701.w702044 p) (fun _ : Unit => n) (w597723 p n F)).toLinearMap)
        (Submodule.mem_inf.2 ⟨w543040 hq h1, w744031 hq hk⟩)
    convert hmem using 1
  · have hx : ∀ v, w033935 p n v ∈ w548977 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1
      (w092745 1 0 v.1.1 * w269440 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · show (1 : v129527 _ _) ∈ w548977 _ _ _ _ (0 * w269440 p _)
        rw [zero_mul, ← C_1]
        exact w437005 _ 1
      · have h := w270500.w236240 (p := p) (K := w080701.w702044 p) (dep := fun _ : Fin 3 => n)
          (ω := (1 : Fin 3 → ℝ))
          ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact h
    exact w744031 (w506493 _ _ hx a x) hE

end lift

theorem w740462 (hW : w780991) : w799280 := by
  intro p _ n d k t F A E κ lam s τ hn hF hA w348608 w552858 hκ w605702 hs h0 w918091 h1 w860464 h2 h2'
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have w066627 : κ * lam = 0 := by
      have h := h2.trans h2'
      push_cast at h
      nlinarith [mul_nonneg hκ w605702]
    refine ⟨w124469 p n A, Submodule.mem_inf.2 ⟨?_, ?_⟩, by rw [sub_self]; exact zero_mem _⟩
    · exact w744031
        (w959188 (p := p) (K := w080701.w702044 p) (dep := fun _ : Fin 3 => n)
        (w305083 := w635352 n) (φ := Fin.castSucc) (ω := 1) (c := 1) (fun _ => rfl) (fun _ => rfl) hA) w348608
    · have w642605 : ∀ l : Fin 2, τ (Fin.castSucc l) ≤ (1 + s) * lam * (1 : Fin 2 → ℝ) l := by
        intro l
        fin_cases l
        · simpa using w918091
        · simpa using w860464
      have hτ : A ∈ w271546 p (w635352 n) (w080701.w702044 p) (fun l => τ (Fin.castSucc l))
          ((1 + s) * lam * E) :=
        w606670.2 fun b hb => (w946431 w642605 b).trans_eq
            (by rw [w949983, w423200.1 hA b hb])
      have hr := w270500.w682818 (p := p) (K := w080701.w702044 p) (dep := fun _ : Fin 3 => n)
        (w103486 := w635352 n) (φ := Fin.castSucc) (fun _ => rfl) hτ
      refine w282860 hr (le_of_eq ?_)
      have e : lam * ((1 + s) * E - κ * ((t : ℝ) - 1)) = (1 + s) * lam * E - κ * lam *
          ((t : ℝ) - 1) := by ring
      rw [e, w066627]
      ring
  · have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have w066627 : 0 ≤ κ * lam := mul_nonneg hκ w605702
    obtain ⟨E₁, w371426, w366950, hψ⟩ := w866886 hW hF hA w552858
    obtain ⟨L, hL⟩ : ∃ L, L = ∑ a ∈ E₁.support.filter (fun a => v957260 p (w092745 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ a ∈ E₁.support.filter (fun a => ¬ v957260 p (w092745 0 1) a < 1),
        monomial a (E₁.coeff a) := ⟨_, rfl⟩
    have hsplit : E₁ = L + H := by
      rw [hL, hH, Finset.sum_filter_add_sum_filter_not]
      exact E₁.as_sum
    have hT : ∀ a ∈ E₁.support, w355209 p n a (some 0) + w355209 p n a (some
        1) + d * w355209 p n a (some 2) +
        d * w355209 p n a none = E ∧ (t : ℝ) ≤ w355209 p n a (some 2) + w355209 p n a none := by
      intro a ha
      have e1 := w138488 (p := p) (n := n) (w941826 1 d) d a
      have e2 := w138488 (p := p) (n := n) (w941826 0 1) 1 a
      rw [w369497, w391268, w518656, w423200.1 w371426 a ha] at e1
      rw [w369497, w391268, w518656] at e2
      have ht := w910113.1 w366950 a ha
      rw [e2] at ht
      constructor <;> linarith
    have hg : ∀ a, v957260 p (w092745 0
        1) a = w355209 p n a none := fun a => by rw [w138488]; simp
    have hxyz : ∀ a, v957260 p (w092745 1 0) a = w355209 p n a (some 0) + w355209 p n a (some
        1) + w355209 p n a
        (some 2) :=
      fun a => by rw [w138488]; simp
    have w313712 : ∀ a, v957260 p (w092745 1 d) a =
        w355209 p n a (some 0) + w355209 p n a (some 1) + w355209 p n a (some
            2) + d * w355209 p n a none :=
      fun a => by rw [w138488]; simp
    have w725008 : ∀ v, w446042 p n F v ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) 1
        (w092745 1 d v.1.1 * w269440 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [w352773]
        have h := w280822 (p := p) hW hF hj
        rw [mul_div_assoc] at h
        refine w671124 (fun l => ?_) (w744031 h le_rfl)
        unfold w941826
        split_ifs
        · simpa using w110546
        · simp
      · rw [w183444]
        have h := w270500.w236240 (p := p) (K := w080701.w702044 p) (ω := (1 : Fin 3 → ℝ))
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact w744031 h le_rfl
    have w217184 : ∀ v, w446042 p n F v ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p) τ
        (w092745 τ (d * (1 + s) * lam) v.1.1 * w269440 p v) := by
      rintro ⟨⟨_ | l, j⟩, hj⟩
      · rw [w352773]
        have h := w280822 (p := p) hW hF hj
        have hs' : (w597723 p n F ()).coeff j ∈ w271546 p (fun _ : Fin 3 => n) (w080701.w702044 p)
            (fun l => (1 + s) * lam * w941826 1 d l)
                ((1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
          w606670.2 fun b hb => by rw [w949983, w423200.1 h b hb]
        have w351924 : ∀ l, τ l ≤ (1 + s) * lam * w941826 1 d l := by
          intro l
          unfold w941826
          split_ifs with hl
          · subst hl
            nlinarith
          · fin_cases l
            · simpa using w918091
            · simpa using w860464
            · exact absurd rfl hl
        refine w282860 (w671124 w351924 hs') (le_of_eq ?_)
        show _ = d * (1 + s) * lam * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        ring
      · rw [w183444]
        have h := w270500.w236240 (p := p) (K := w080701.w702044 p) (ω := τ)
          (dep := fun _ : Fin 3 => n) ⟨(l, j), hj⟩ 1
        rw [pow_one, Nat.cast_one, one_mul] at h
        exact w744031 h le_rfl
    refine ⟨w950443 p n F L, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have w745764 := (hT a (Finset.mem_filter.1 ha).1).1
      refine w282860 (w044226 _ _ w725008 a _) ?_
      rw [w313712]
      nlinarith [w369341 p n a (some 0), w369341 p n a (some 1), w369341 p
          n a (some 2),
        w369341 p n a none, mul_nonneg (sub_nonneg.2 w110546) (w369341 p n a (some 2))]
    · rw [hL, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨w350689, w158765⟩ := Finset.mem_filter.1 ha
      obtain ⟨w745764, ht'⟩ := hT a w350689
      have w828013 : w355209 p n a none < 1 := by rw [← hg]; exact w158765
      have w404670 := w369341 p n a (some 0)
      have w857782 := w369341 p n a (some 1)
      have w944431 := w369341 p n a (some 2)
      have w599381 := w369341 p n a none
      refine w282860 (w044226 _ _ w217184 a _) ?_
      rw [w138488, ← w745764]
      nlinarith [mul_le_mul_of_nonneg_right w918091 w404670, mul_le_mul_of_nonneg_right w860464 w857782,
        mul_le_mul_of_nonneg_right h2' w944431,
        mul_le_mul_of_nonneg_left (show (t : ℝ) - 1 ≤ w355209 p n a (some 2) by linarith) w066627]
    · have e : w124469 p n A - w950443 p n F L = w950443 p n F H := by
        rw [← hψ, hsplit, map_add, add_sub_cancel_left]
      rw [e, hH, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      obtain ⟨w350689, w158765⟩ := Finset.mem_filter.1 ha
      obtain ⟨w745764, _⟩ := hT a w350689
      have w828013 : 1 ≤ w355209 p n a none := by rw [← hg]; exact not_lt.1 w158765
      have w404670 := w369341 p n a (some 0)
      have w857782 := w369341 p n a (some 1)
      have w944431 := w369341 p n a (some 2)
      have w876380 : 0 ≤ (d : ℝ) * w355209 p n a (some 2) := mul_nonneg (by positivity) w944431
      have w191137 : w355209 p n a none ≤ d * w355209 p n a none := le_mul_of_one_le_left (by
          linarith) w110546
      have w021522 : w355209 p n a (some 2) ≤ d * w355209 p n a (some
          2) := le_mul_of_one_le_left w944431 w110546
      exact w793513 a _ (by rw [hg]; exact w828013) (by rw [hg]; linarith)
        (by rw [hxyz]; linarith)


end w403962.w926509
