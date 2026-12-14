import P.M79422

noncomputable section

namespace w439130.w618655

open MvPolynomial w902588

namespace w849638

def w851305 (n : ℕ) (C : w523303) (y : ℕ × ℕ → ℂ) : Prop :=
  (Irreducible (w455305 n y) ∧ (w455305 n y).totalDegree ≤ n) ∧ aeval C.z (w455305 n y) = 0

theorem w340969 (pl : w975403) {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (h : G.totalDegree ≤ n) : ∃ y, w455305 n y = G :=
  ⟨_, pl.w069986 G n fun j => (degreeOf_le_totalDegree G j).trans h⟩

theorem w641312 (pl : w975403) {n : ℕ} {C : w523303} (h : C.w943908 n) : ∃ y, w851305 n C y := by
  obtain ⟨G, h0, hd, hG⟩ := h
  obtain ⟨G', hi, w672845, hG'⟩ := pl.w403806 C G h0 hG
  have hd' : G'.totalDegree ≤ n := (totalDegree_le_of_dvd_of_isDomain w672845 h0).trans hd
  obtain ⟨y, rfl⟩ := w340969 pl hd'
  exact ⟨y, ⟨hi, hd'⟩, hG'⟩

theorem w851305.v957260 {n : ℕ} {C : w523303} {y} (h : w851305 n C y) : C.w943908 n := ⟨_, h.1.1.ne_zero, h.1.2, h.2⟩

abbrev w110973 (pl : w975403) (Γ : w289150) (n : Γ.P → ℕ) : w289150 :=
  Γ.ext (fun π _ => {C : w523303 // C.w943908 (n π)}) (fun _ => ℕ × ℕ) (fun π _ a y => w851305 (n π) a.1 y)
    fun _ _ a => w641312 pl a.2

def swap (pl : w975403) (Γ : w289150) (n : Γ.P → ℕ) :
    Hom ((w110973 pl Γ n).v952775 fun _ => Fin 2) (w110973 pl (Γ.v952775 fun _ => Fin 2) n) :=
  ⟨fun p => p, w733139.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

theorem v539520 (dl : w081967) (w344057 : w285275) (pl : w975403) (Γ : w289150) {n : Γ.P → ℕ} (w482155 : w733139 n) :
    w628217 (w110973 pl Γ n) fun _ x => x.2.1 := by
  refine ⟨⟨n, w482155, fun _ x => x.2.2⟩, ?_⟩
  have E := dl.w620906 (Γ := Γ.v952775 fun _ => Fin 2) (Y := fun π _ => {C : w523303 // C.w943908 (n π)})
    (W := fun _ => ℕ × ℕ) (r := fun π _ a y => w851305 (n π) a.1 y) (h := fun _ _ a => w641312 pl a.2)
    (R := fun _ x a => a.1.w662836 x.2) (R' := fun π x y => eval x.2 (w455305 (n π) y) = 0) ?_ ?_
  · exact v282432.pull E (swap pl Γ n)
  · exact w344057.eq (pl.w780666 (Γ := (Γ.v952775 fun _ => Fin 2).v952775 fun _ => ℕ × ℕ) w482155 (dl.var _)
      ((dl.var (Γ := Γ) fun _ => Fin 2).pull (Hom.w642841 (Γ.v952775 fun _ => Fin 2) fun _ => ℕ × ℕ))) w344057.zero
  · intro π x a y hr
    exact pl.on a.1 _ hr.1.1 hr.2 _

theorem w118672 (dl : w081967) (w344057 : w285275) (pl : w975403) {G : MvPolynomial (Fin 2) ℂ} (hi : Irreducible G)
    {C C' : w523303} (h : aeval C.z G = 0) (h' : aeval C'.z G = 0) (Γ : w289150) (R) (hR : w077656 Γ R) (π x) :
    R π x C ↔ R π x C' := by
  obtain ⟨y, hy⟩ := w340969 pl (le_refl G.totalDegree)
  have N : w851305 G.totalDegree C y := by unfold w851305; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h⟩
  have N' : w851305 G.totalDegree C' y := by unfold w851305; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h'⟩
  obtain ⟨c, -, hc⟩ := hR (w110973 pl Γ fun _ => G.totalDegree) (Hom.w974621 Γ _ _ _ _) _
    (v539520 dl w344057 pl Γ (.const G.totalDegree))
  obtain ⟨R', -, hR'⟩ := hc π
  obtain ⟨w253539, h0⟩ := Γ.ex π x
  exact (hR' ⟨x, ⟨C, N.v957260⟩⟩ (Sum.elim w253539 y) ⟨h0, N⟩).trans (hR' ⟨x, ⟨C', N'.v957260⟩⟩ (Sum.elim w253539 y) ⟨h0, N'⟩).symm

end w849638

open w849638

theorem w460585 : w819972 := by
  intro dl w344057 pl
  constructor
  · intro Γ R n w482155 hR
    refine v282432.congr (dl.w691976 (Γ := Γ) (Y := fun π _ => {C : w523303 // C.w943908 (n π)})
      (W := fun _ => ℕ × ℕ) (r := fun π _ a y => w851305 (n π) a.1 y) (h := fun _ _ a => w641312 pl a.2)
      (R := fun π x a => R π x a.1) ?_ ?_)
      fun π x => ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
    · refine v282432.congr (pl.w261645 (Γ := Γ.v952775 fun _ => ℕ × ℕ) w482155 (dl.var _))
        fun π x => ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨C, hC⟩ := pl.w482450 _ h.1
      exact ⟨⟨C, w851305.v957260 ⟨h, hC⟩⟩, h, hC⟩
    · exact hR (w110973 pl Γ n) (Hom.w974621 Γ _ _ _ _) _ (v539520 dl w344057 pl Γ w482155)
  · intro G h0
    let l := (UniqueFactorizationMonoid.factors G).toList
    have hl : ∀ i : Fin l.length, Irreducible (l.get i) := fun i =>
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.1 (List.get_mem l i))
    choose T hT using fun i => pl.w482450 _ (hl i)
    refine ⟨l.length, T, fun C hC => ?_⟩
    obtain ⟨G', hi, w672845, hG'⟩ := pl.w403806 C G h0 hC
    obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h0 hi w672845
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hq : q ∈ l)
    obtain ⟨u, hu⟩ := ha
    exact ⟨i, w118672 dl w344057 pl (hl i) (by rw [← hu, map_mul, hG', zero_mul]) (hT i)⟩
  · intro P _ n w482155
    exact ⟨w110973 pl (.v929462 P) n, Hom.w974621 _ _ _ _ _, _, v539520 dl w344057 pl (.v929462 P) w482155, fun π => π, w733139.id',
      fun _ => rfl, fun π C₀ h => ⟨⟨PUnit.unit, ⟨C₀, h⟩⟩, rfl⟩⟩

end w439130.w618655
