import Five.E46.Data

namespace Five.E46
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

private theorem pass32_1 : Range w3 w2 1 501 :=
  oneRange _ _ 1 500 (by decide +kernel)

private theorem pass32_501 : Range w3 w2 501 1001 :=
  oneRange _ _ 501 500 (by decide +kernel)

private theorem pass32_1001 : Range w3 w2 1001 1501 :=
  oneRange _ _ 1001 500 (by decide +kernel)

private theorem pass32_1501 : Range w3 w2 1501 2001 :=
  oneRange _ _ 1501 500 (by decide +kernel)

private theorem pass32_2001 : Range w3 w2 2001 2501 :=
  oneRange _ _ 2001 500 (by decide +kernel)

private theorem pass32_2501 : Range w3 w2 2501 3001 :=
  oneRange _ _ 2501 500 (by decide +kernel)

private theorem pass32_3001 : Range w3 w2 3001 3501 :=
  oneRange _ _ 3001 500 (by decide +kernel)

private theorem pass32_3501 : Range w3 w2 3501 4001 :=
  oneRange _ _ 3501 500 (by decide +kernel)

private theorem pass32_4001 : Range w3 w2 4001 4501 :=
  oneRange _ _ 4001 500 (by decide +kernel)

private theorem pass32_4501 : Range w3 w2 4501 5001 :=
  oneRange _ _ 4501 500 (by decide +kernel)

private theorem pass32_5001 : Range w3 w2 5001 5501 :=
  oneRange _ _ 5001 500 (by decide +kernel)

private theorem pass32_5501 : Range w3 w2 5501 6001 :=
  oneRange _ _ 5501 500 (by decide +kernel)

private theorem pass32_6001 : Range w3 w2 6001 6501 :=
  oneRange _ _ 6001 500 (by decide +kernel)

private theorem pass32_6501 : Range w3 w2 6501 7001 :=
  oneRange _ _ 6501 500 (by decide +kernel)

private theorem pass32_7001 : Range w3 w2 7001 7501 :=
  oneRange _ _ 7001 500 (by decide +kernel)

private theorem pass32_7501 : Range w3 w2 7501 8001 :=
  oneRange _ _ 7501 500 (by decide +kernel)

private theorem pass32_8001 : Range w3 w2 8001 8501 :=
  oneRange _ _ 8001 500 (by decide +kernel)

private theorem pass32_8501 : Range w3 w2 8501 9001 :=
  oneRange _ _ 8501 500 (by decide +kernel)

private theorem pass32_9001 : Range w3 w2 9001 9501 :=
  oneRange _ _ 9001 500 (by decide +kernel)

private theorem pass32_9501 : Range w3 w2 9501 10001 :=
  oneRange _ _ 9501 500 (by decide +kernel)

private theorem pass32_10001 : Range w3 w2 10001 10501 :=
  oneRange _ _ 10001 500 (by decide +kernel)

private theorem pass32_10501 : Range w3 w2 10501 11001 :=
  oneRange _ _ 10501 500 (by decide +kernel)

private theorem pass32_11001 : Range w3 w2 11001 11440 :=
  oneRange _ _ 11001 439 (by decide +kernel)

theorem safe32 : Range w3 w2 1 11440 :=
  (merge (merge (merge (merge pass32_1 pass32_501) (merge pass32_1001 (merge pass32_1501 pass32_2001))) (merge (merge pass32_2501 (merge pass32_3001 pass32_3501)) (merge pass32_4001 (merge pass32_4501 pass32_5001)))) (merge (merge (merge pass32_5501 (merge pass32_6001 pass32_6501)) (merge pass32_7001 (merge pass32_7501 pass32_8001))) (merge (merge pass32_8501 (merge pass32_9001 pass32_9501)) (merge pass32_10001 (merge pass32_10501 pass32_11001)))))

end Five.E46
