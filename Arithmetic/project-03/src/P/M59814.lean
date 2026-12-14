module
public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

theorem w865922 (hN : w043152) (hP : w855915) (hU : w611955)
    (hB : w802005) (hV : w534574) (hC : w621736)
    (hA : w797410) : w794194 :=
  fun w459078 => hA hV (hB hP (hU w459078 hN)) hC

theorem w409528 (A : ℕ → ℕ → ℕ) (hV : w534574)
    (hU : w328538 A) (hA : w239410 A) : w665815 A :=
  fun w459078 => hA hV (hU w459078)

theorem w696398 (A : ℕ → ℕ) (w006444 : w284796) (hCF : w036020)
    (w420806 : w527533) (w551916 : w159165) (hV : w534574)
    (w374189 : w143903 A) (w270582 : w442208) (w120792 : w166759 A)
    (hAs : w291862 A) : w250879 A :=
  fun w512847 => hAs (w120792 (w420806 w006444 hCF) w551916 hV (w374189 w512847) w270582) (w420806 w006444 hCF)

theorem w895882 (w006444 : w284796) (hCF : w036020)
    (w420806 : w527533) (w551916 : w159165) (hV : w534574)
    (w374189 : ∀ A, w143903 A) (w270582 : w442208) (w120792 : ∀ A, w166759 A)
    (hAs : ∀ A, w291862 A) : w913409 := by
  intro w512847
  choose A hA using w512847
  exact ⟨w451601 A, w696398 A w006444 hCF w420806 w551916 hV (w374189 A) w270582 (w120792 A)
    (hAs A) hA⟩

theorem w277073 (w006444 : w284796) (hCF : w036020)
    (w420806 : w527533) (w551916 : w159165) (hV : w534574)
    (w374189 : ∀ A, w143903 A) (w270582 : w442208) (w120792 : ∀ A, w166759 A)
    (hAs : ∀ A, w291862 A) (hS : w433304) (hBC : w790522) :
    w429768 := by
  rintro ⟨A, w539986, hA⟩
  exact hS (fun x => w451601 A x.1 x.2.1 x.2.2.1 x.2.2.2) (hBC A w539986)
    (w696398 A w006444 hCF w420806 w551916 hV (w374189 A) w270582 (w120792 A) (hAs A) hA)

theorem w067197 (hN : w043152) (hP : w855915) (hU : w611955)
    (hB : w802005) (hV : w534574) (hC : w621736)
    (hA : w797410) (w239323 : w787658) (hW : w263180) :
    w901359 := by
  intro w459078 K _ _ N k m B A G w057948
  have hE := w865922 hN hP hU hB hV hC hA w459078
  have w181343 : {n : Fin k → ℤ | ∀ l, MvPolynomial.eval (fun x => w043302 B A n x.1 x.2) (G l) = 0}
      = ⋂ l, {n | MvPolynomial.eval (fun x => w043302 B A n x.1 x.2) (G l) = 0} := by
    ext n
    simp
  rw [w181343]
  refine hC.2.2 k (Fin m) _ fun l => ?_
  obtain ⟨r, a, β, h⟩ := hW w239323 K N k B A w057948 (G l)
  have hl : {n : Fin k → ℤ | MvPolynomial.eval (fun x => w043302 B A n x.1 x.2) (G l) = 0}
      = {n | w289890 a β n = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, h n]
  rw [hl]
  exact hE K r k a β

end w439130.v447140.v804606
