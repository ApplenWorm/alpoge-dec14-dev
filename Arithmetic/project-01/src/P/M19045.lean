module
public import P.M14192
public import P.M86538
public import P.M62637
public import P.M70507
public import P.M96576
public import P.M37290
public import P.M49449
public import P.M76903
public import P.M23023
public import P.M97977
public import P.M53016
public import P.M87310
public import P.M28764
public import P.M12110
public import P.M68993
public import P.M66139
public import P.M94738
public import P.M52574
public import P.M14171
public import P.M38121
public import P.M15682
public import P.M88499
public import P.M78379
public import P.M79065
public import P.M04888
public import P.M63442
public import P.M11528
public import P.M50940
public import P.M33461
public import P.M72544
public import P.M68133
public import P.M04620
public import P.M40525
public import P.M76833
public import P.M13703
public import P.M16278
public import P.M45379
public import P.M49842
public import P.M10467

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w845385 : w309734 :=
  w836010 w965425
    (w689312 w484204 w034875
      w852919 w344276 w740085)
    (w203467 w613825 w931310)
    (w450176 w931310)
    (w832379 w056993 w047419
      w766584 w344276 w740085)
    (w271031 w613825 w931310)
    (w549955 w931310) w218346
    (w335517 w931310) w674963
    w524170

theorem w172113 : w950671 :=
  w694105 (w781074 w062430)
    w757619 (w954081 w661263)

theorem w891103 (B : ℕ → ℕ) (hB : Computable B) (hC : w439130.w109773 B) :
    w400498 :=
  w612583
    (w087669 B hB hC w933243 w916489)
    w172113

theorem w197821 (B : ℕ → ℕ) (hB : Computable B) (hC : w439130.w109773 B) :
    w316986 :=
  w215714 (w891103 B hB hC) w517460
    w325941 w391812 w484947
    w873714 w153020 w963496
    w845385 w130176 w965425

theorem w995642 (B : ℕ → ℕ) (hB : Computable B) (hC : w439130.w109773 B)
    (hθ : w524339) :
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ w817843 M₀ C :=
  w886475 hθ (w197821 B hB hC) w255203
    w224602

theorem w367454 (B : ℕ → ℕ) (hB : Computable B) (hC : w439130.w109773 B)
    (hθ : w524339) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ}
    (w930309 : Computable₂ M₁) (w256463 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (w606080 : Computable M₂) (h₁ : w770433 M₁ C₁) (h₂ : w576229 M₂)
    (hd : w074458) : w008643 := by
  obtain ⟨w461580, C₈, w454194, w684177, h₈⟩ := w995642 B hB hC hθ
  exact w105247 w930309 w256463 w606080 w454194 w684177 h₁ h₂ h₈ hd

end w439130.w611278
