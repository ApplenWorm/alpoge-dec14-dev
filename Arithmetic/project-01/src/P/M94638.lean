import P.M12966

namespace w439130.w078010

theorem w657195 (chain : w196196) (mono : w520516) (w820266 : w867281)
    (change : w137077) (weight : w597423) (degree : w239954) (w208618 : w879969)
    (w329651 : w903564) (w713816 : w768940) (top : w229084) (w046266 : w788373)
    (w316019 : w024490) (w464261 : w841490) (inverse : w316414) (w691511 : w938478)
    (shift : w145178) (step : w676377) (w400053 : w356390) (w842031 : w412773) :
    w120000 := by
  intro span linear w960936 normal w667821 w907641 G hG
  have inv := inverse span
  exact w842031 chain span weight w329651 w713816 degree
    (step span w960936 weight (top span normal mono weight w713816)
      (w464261 span linear w960936 w907641 weight (w046266 span w667821 w208618 weight)
        (w316019 span linear change))
      (w691511 span linear change inv))
    (shift span linear w820266 weight inv) G (w400053 span degree G hG)

end w439130.w078010
