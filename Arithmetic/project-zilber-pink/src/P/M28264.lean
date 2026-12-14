import P.M13139

set_option autoImplicit false
namespace w740358
open w581521 w175273 w175273.w892357 w810138.F
def w255430 (k : ℕ) : Prop := w294480 k fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, w496948 l x →
  w989219 (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) ∧ dim (B.X r) (w357546 (w228768 (w228282.co M) θ)) (w059429 M (v460018 l x)) = w457948 l x
structure w409063 (k : ℕ) : Prop where
  (lb : w084172 k) (mod : w282578 k) (w914363 : w918180 k) (cl : w523886 k) (w158399 : w653414 k) (alg : w809032 k) (w084031 : w255430 k) (w729383 : w176406 k) (as : w925510 k)
  (w126701 : w512508 k) (w935624 : w955022 k) (w443035 : ∀ S, w074711 k S) (spec : ∀ S, w238545 k S) (w131841 : w549248 k) (w095070 : w772392 k) (w695730 : w663183 k) (w059429 : w054491 k)
structure w710034 (k : ℕ) : Prop extends w409063 k where
  (rel : w954978 k) (w981778 : w282450 k)
def w350316 (k : ℕ) (S : w911996) : Prop := ∀ g, w056784.w054713 k g fun M => ∀ a : w529675 g M, Nonempty (w417289 S a)
theorem v395425 {k g M : ℕ} (l : w056784.v080436 k g M) : 3 ∣ M :=
  l.v177035 (by norm_num) (w299695.w718892 k (by omega))
end w740358
