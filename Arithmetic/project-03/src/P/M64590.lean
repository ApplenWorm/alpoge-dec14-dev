module
public import P.M11785

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w566291
open w174872

variable {g : ℕ}

def w348245 (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ := fun j => (n j : ℚ) / M

def v500975 (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : v752461 g M := fun j => (n j : ZMod (M ^ 2))

theorem w427217 (l q q' : Fin g ⊕ Fin g → ℚ) : v137121 l (q + q') = v137121 l q + v137121 l q' := by
  unfold v137121
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem w866388 (l q : Fin g ⊕ Fin g → ℚ) : v137121 l (-q) = -v137121 l q := by
  unfold v137121
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

def w494982 (M : ℕ) (P : AddSubgroup (Fin g ⊕ Fin g → ℚ)) : AddSubgroup (v752461 g M) where
  carrier := {a | ∃ n, v500975 M n = a ∧ w348245 M n ∈ P}
  zero_mem' := ⟨0, by funext j; simp [v500975], by convert P.zero_mem using 1; funext j; simp [w348245]⟩
  add_mem' := by
    rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
    exact ⟨n + n', by funext j; simp [v500975], by convert P.add_mem hn hn' using 1; funext j; simp [w348245, add_div]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl, hn⟩
    exact ⟨-n, by funext j; simp [v500975], by convert P.neg_mem hn using 1; funext j; simp [w348245, neg_div]⟩

theorem w863623 {M : ℕ} (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : v500975 M n = v500975 M n') :
    ∃ k : Fin g ⊕ Fin g → ℤ, w348245 M n = w348245 M n' + fun j => (M : ℚ) * k j := by
  have hk : ∀ j, ∃ k : ℤ, n j = n' j + (M : ℤ) ^ 2 * k := fun j => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n' j) (n j) (M ^ 2)).1 (congrFun h j).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hk
  have w646646 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨k, funext fun j => ?_⟩
  simp only [w348245, Pi.add_apply]
  rw [hk j]
  push_cast
  field_simp

theorem w697283 {M : ℕ} (hM : 0 < M) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) {n : Fin g ⊕ Fin g → ℤ} :
    v500975 M n ∈ w494982 M P ↔ w348245 M n ∈ P := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨n', h, hn'⟩
  obtain ⟨k, hk⟩ := w863623 hM h.symm
  rw [hk]
  exact P.add_mem hn' (hP k)

theorem w799957 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) (hden : ∀ q ∈ P, ∃ n, q = w348245 M n)
    (Q : (Fin g → ℂ) → Prop) (hQ : ∀ z, Q z ↔ ∃ q ∈ P, z = w443008 τ q) : v760179 τ M Q (w494982 M P) := by
  intro z
  rw [hQ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, rfl⟩ := hden q hq
    exact ⟨n, rfl, (w697283 hM hP).2 hq⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨w348245 M n, (w697283 hM hP).1 hn, rfl⟩

def w753724 (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g ⊕ Fin g → ℚ) →+ (Fin g → ℂ) := AddMonoidHom.mk' (w443008 τ) (w237770 τ)

public theorem w121224 : w376825 := by
  intro w246785 _ g M hM τ hEven hτ E _ _ x hx Θ Λ hT w453616 w585917
  obtain ⟨-, -, -, -, hinj, -⟩ := w246785 g M hM τ hEven hτ
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have w646646 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let w595005 : AddSubgroup (Fin g ⊕ Fin g → ℚ) := Λ.comap (w753724 τ)
  have hint : ∀ q ∈ w595005, ∃ k : Fin g ⊕ Fin g → ℤ, q = fun j => (k j : ℚ) := by
    intro q hq
    obtain ⟨k, hk⟩ := w453616 _ hq
    refine ⟨k, hinj ?_⟩
    change w443008 τ q = _ at hk
    rw [hk]
    congr 1
    funext j
    simp
  have w050199 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ w595005 := fun k => w585917 _ ⟨k, rfl⟩
  let PD : AddSubgroup (Fin g ⊕ Fin g → ℚ) :=
    { carrier := {q | ∀ l ∈ w595005, ∃ k : ℤ, v137121 l q = k}
      zero_mem' := fun l _ => ⟨0, by simp [v137121]⟩
      add_mem' := fun {q q'} hq hq' l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        obtain ⟨k', hk'⟩ := hq' l hl
        exact ⟨k + k', by rw [w427217, hk, hk']; push_cast; ring⟩
      neg_mem' := fun {q} hq l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        exact ⟨-k, by rw [w866388, hk]; push_cast; ring⟩ }
  have w139860 : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ PD := by
    intro k l hl
    obtain ⟨l', rfl⟩ := hint l hl
    exact ⟨∑ i, (l' (.inl i) * (M * k (.inr i)) - l' (.inr i) * (M * k (.inl i))), by simp [v137121]⟩
  have w556751 : ∀ q ∈ w595005, ∃ n, q = w348245 M n := by
    intro q hq
    obtain ⟨k, rfl⟩ := hint q hq
    exact ⟨fun j => M * k j, funext fun j => by simp [w348245]; field_simp⟩
  have w096210 : ∀ q ∈ PD, ∃ n, q = w348245 M n := by
    intro q hq
    have hc : ∀ j, ∃ c : ℤ, (M : ℚ) * q j = c := by
      intro j
      cases j with
      | inl i =>
        obtain ⟨k, hk⟩ := hq _ (w050199 (Pi.single (Sum.inr i) 1))
        have e : v137121 (fun j => (M : ℚ) * ((Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            -((M : ℚ) * q (Sum.inl i)) := by
          simp [v137121, Pi.single_apply]
        exact ⟨-k, by push_cast; linarith⟩
      | inr i =>
        obtain ⟨k, hk⟩ := hq _ (w050199 (Pi.single (Sum.inl i) 1))
        have e : v137121 (fun j => (M : ℚ) * ((Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            (M : ℚ) * q (Sum.inr i) := by
          simp [v137121, Pi.single_apply]
        exact ⟨k, by linarith⟩
    choose c hc using hc
    exact ⟨c, funext fun j => by simp only [w348245]; rw [← hc j]; field_simp⟩
  refine ⟨w494982 M w595005, w494982 M PD, ⟨?_, ?_⟩, w799957 hM τ w050199 w556751 _ ?_,
    w799957 hM τ w139860 w096210 _ ?_⟩
  · rintro a ⟨n, rfl, hn⟩
    obtain ⟨n', h1, h2⟩ := (hT.periods (w443008 τ (w348245 M n))).1 (w453616 _ hn)
    have hnn : n = n' := by
      funext j
      have h3 := congrFun (hinj h1) j
      simp only [w348245] at h3
      rw [div_left_inj' w646646] at h3
      exact_mod_cast h3
    subst hnn
    exact h2
  · intro m
    obtain ⟨n, rfl⟩ : ∃ n, v500975 M n = m := ⟨w854715 m, w955806 m⟩
    rw [w697283 hM w139860]
    constructor
    · rintro hD a ⟨w173738, rfl, hna⟩
      obtain ⟨l, hl⟩ := hint _ hna
      have w828628 : w173738 = fun j => (M : ℤ) * l j := by
        funext j
        have h3 := congrFun hl j
        simp only [w348245] at h3
        rw [div_eq_iff w646646] at h3
        have h4 : (w173738 j : ℚ) = M * l j := by rw [h3]; ring
        exact_mod_cast h4
      subst w828628
      obtain ⟨k, hk⟩ := hD _ (hl ▸ hna)
      exact (hT.pair l n).2 ⟨k, hk⟩
    · intro hfix q hq
      obtain ⟨l, rfl⟩ := hint q hq
      have haG : v500975 M (fun j => (M : ℤ) * l j) ∈ w494982 M w595005 :=
        ⟨_, rfl, by convert hq using 1; funext j; simp [w348245]; field_simp⟩
      exact (hT.pair l n).1 (hfix _ haG)
  · intro z
    show z ∈ Λ ↔ _
    refine ⟨fun hz => ?_, fun ⟨q, hq, w904699⟩ => w904699 ▸ hq⟩
    obtain ⟨k, hk⟩ := w453616 z hz
    exact ⟨_, show w443008 τ _ ∈ Λ from hk ▸ hz, hk⟩
  · intro z
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h2, h1⟩ => ⟨q, h1, h2⟩⟩

end w566291
end w439130.w611278.Dual
