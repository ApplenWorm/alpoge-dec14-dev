import P.M04705
import P.M79082

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448 w949381.w877358 w949381.w576900
open w357961.w560388 (w689164 w850890)

section w395860
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → v608917 p}

variable (p dep N y) in
private def w449815 (w : w357961.w560388.w689164 (w667447 L V)) : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) dep) :=
  (w938566 p dep N y w).map (w722469 p dep (w080701.w702044 p) N).subtype

private theorem w876127 {w : w357961.w560388.w689164 (w667447 L V)} {Q : v129527 (w080701.w702044 p) dep} :
    Q ∈ w449815 p dep N y w ↔ w612697 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem w454063 (w w' : w357961.w560388.w689164 (w667447 L V)) :
    w449815 p dep N y (w ⊓ w') = w449815 p dep N y w ⊔ w449815 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem w039775 {w : w357961.w560388.w689164 (w667447 L V)} {l : List (w357961.w560388.w689164 (w667447 L V))}
    {Q : v129527 (w080701.w702044 p) dep} (h : Q ∈ w449815 p dep N y w) (hl : ∀ x ∈ l, Q ∈ w449815 p dep N y x) :
    Q ∈ w449815 p dep N y (.v350108 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := w876127.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := w876127.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact w876127.2 ⟨h1, h2, h3⟩

private theorem w129674 {v : V} {T : Finset L} {θ : ℝ} {Q : v129527 (w080701.w702044 p) dep}
    (h : Q ∈ w722469 p dep (w080701.w702044 p) N) (hQ : Q ∈ w084218 dep (w080701.w702044 p) (y v) (w502878 T) (θ * N)) :
    Q ∈ w449815 p dep N y (.atom (.t v T θ)) :=
  w876127.2 ⟨h, hQ⟩
end w395860

private theorem w053212 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime] (y : w300491 p L (w080701.w702044 p)) (l : L)
    (h : 0 < dep l) : v159054 dep (w080701.w702044 p) y (X (w057773 l h)) = C ((y l).coeff 0) + X (w057773 l h) := by
  rw [v159054, ev, aeval_X]
  show ((w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) dep) y + w317477 p dep (w080701.w702044 p) : w300491 p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, w390454 l h]
  rfl

private theorem w337267 {p : ℕ} [Fact p.Prime] {w : v608917 p} (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem w418795 [v074912] : w072739 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A w231127 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < w198376 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < w198376 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have w094317 : v602423 (κ := κ) (φ := Unit) (s := s) p (m + 1) (w199037 p _ _ (X (pl i))) = X (w057773 _ hm0) ^ p ^ m := by
    rw [w199037, aeval_X, map_pow, w390454 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [w094317]
  have w116464 := fun ω j => w382667 (p := p) (K := w080701.w702044 p) (ω := ω) hm0 rfl j
  have w442854 := fun ω j => w382667 (p := p) (K := w080701.w702044 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at w442854
  have w155840 : (X (w057773 _ h0) : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) ∈ w271546 p _ _ 1 k := by
    have := w270500.w123060 (w442854 1 1)
    rw [pow_one] at this
    exact w288042 (by simpa using hk) this
  have w235958 : (X (w057773 _ hm0) ^ p ^ m : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) ∈ w271546 p _ _ 1 k := by
    have := w270500.w123060 (w116464 1 1)
    rw [pow_one] at this
    exact w288042 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (w067630 ι (m + 1) s k + 1), v159054 (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p)
      (w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (w057773 _ hm0) ^ p ^ m - X (w057773 _ h0)) ∈ w360719 p _ _ (w502878 (w591434 κ i)) 1 := fun g => by
    have w220987 : w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : v608917 p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have w917920 : w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : v608917 p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : v608917 p) = ((g (pl i) : ℕ) : v608917 p) := map_natCast _ _
    rw [map_sub, map_pow, w053212, w053212, w220987, w917920, add_pow_char_pow, ← map_pow, w337267 hw,
      add_sub_add_left_eq_sub]
    have h1 := w270500.w215250 (w116464 (w502878 (w591434 κ i)) 1)
    have h2 := w270500.w215250 (w442854 (w502878 (w591434 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, w502878, ite_eq_left (by simp [w591434])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have w253539 : w197712 (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (w057773 _ hm0) ^ p ^ m : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) = U at w235958 iU ⊢
  generalize (X (w057773 _ h0) : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) = π at w442854 w155840 iU ⊢
  refine w876127.1 ?_
  have w094317 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [w454063, w094317, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have w618255 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have w903384 : π ^ j * (U - π) ^ (E - j) * A ∈ w722469 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) N :=
    w270500.w521463 (w294710 (w294710 (w539713 w155840 j) (w539713 (Submodule.sub_mem _ w235958 w155840) _)) hA) (by
      rw [Nat.cast_sub w618255]
      linarith)
  by_cases hj' : (gg + w864701 k s) * N < j
  · refine Submodule.mem_sup_right (w129674 w903384 ?_)
    rw [w253539, w290997, mul_assoc]
    refine w270500.w451970 (w270500.w014659 _)
      (w270500.w778541 (w270500.w215250 (w442854 _ j)) ?_) _
    rwa [w502878, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have w623496 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ w449815 p _ N (w197712 (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (w591434 κ i) (2 * w864701 k s))) := fun g =>
      w129674 w903384 (w260367 (w270500.w014659 _) (iU g) (by
        rw [Nat.cast_sub w618255]
        linarith) _ _)
    refine Submodule.mem_sup_left (w039775 (w623496 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w623496 _

end w439130.w949381.w391179.Over
