import P.M92620

namespace w439130.w906888.v602443.w961244
open w439130.w906888.v602443

theorem w092799 (assemble : w410790) (le : w738644) (w474366 : w132129) : w589591 :=
  assemble le w474366

theorem w258321 (assemble : w524128) (w685139 : w968291) (summable : w497794)
    (w475172 : w497794 → w858607) (sup : w497794 → w267140)
    (inf : w968291 → w497794 → w625538) (lower : w497794 → w914694) (w474366 : w132129) :
    w994861 :=
  assemble (sup summable) (inf w685139 summable) (lower summable) w474366 (w475172 summable)

end w439130.w906888.v602443.w961244
